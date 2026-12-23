/-
Measures on the zero set of independent linear forms.
-/
import Canon.Lemmas.AndersenKashaev.KernelMeasure
import Canon.QuantumTeichmuller.PartitionFunction
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Slice measures

A slice measure of a surjective linear map `f : ℝ^ι → ℝ^κ` is carried by its kernel and integrates
with Lebesgue measure of the values to Lebesgue measure.  The constraint measure of a
triangulation is the slice measure of its face forms; slice measures follow the elimination of
variables.

## Main results

* `QuantumTeichmuller.IsSliceMeasure.eq_constraintMeasure`
* `QuantumTeichmuller.IsSliceMeasure.elimination`
-/

noncomputable section

open MeasureTheory Measure

namespace QuantumTeichmuller

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A slice measure: carried by the kernel of `f`, and its product with Lebesgue measure goes to
Lebesgue measure along every section of `f`. -/
structure IsSliceMeasure (f : (ι → ℝ) →ₗ[ℝ] κ → ℝ) (μ : Measure (ι → ℝ)) : Prop where
  /-- The measure is s-finite. -/
  sfinite : SFinite μ
  /-- The measure is carried by the kernel. -/
  ae_eq_zero : ∀ᵐ x ∂μ, f x = 0
  /-- The measure splits Lebesgue measure along every section. -/
  measurePreserving : ∀ s : (κ → ℝ) →ₗ[ℝ] ι → ℝ, f ∘ₗ s = LinearMap.id →
    MeasurePreserving (fun p : (ι → ℝ) × (κ → ℝ) => p.1 + s p.2) (μ.prod volume) volume

/-- Adding a linear image of the values of `f` in its kernel preserves Lebesgue measure. -/
theorem measurePreserving_add_comp (f : (ι → ℝ) →ₗ[ℝ] κ → ℝ) (N : (κ → ℝ) →ₗ[ℝ] ι → ℝ)
    (hN : f ∘ₗ N = 0) : MeasurePreserving (fun x => x + N (f x)) volume volume := by
  classical
  let T : (ι → ℝ) →ₗ[ℝ] ι → ℝ := LinearMap.id + N ∘ₗ f
  have hdet : LinearMap.det T = 1 := by
    rw [← LinearMap.det_toMatrix', map_add, LinearMap.toMatrix'_id, LinearMap.toMatrix'_comp,
      Matrix.det_one_add_mul_comm, ← LinearMap.toMatrix'_comp, hN, map_zero, add_zero,
      Matrix.det_one]
  refine ⟨T.continuous_of_finiteDimensional.measurable, ?_⟩
  change Measure.map T volume = volume
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (by rw [hdet]; norm_num), hdet]
  simp

/-- One section suffices. -/
theorem IsSliceMeasure.of_section {f : (ι → ℝ) →ₗ[ℝ] κ → ℝ} {μ : Measure (ι → ℝ)} [SFinite μ]
    (h0 : ∀ᵐ x ∂μ, f x = 0) {s : (κ → ℝ) →ₗ[ℝ] ι → ℝ} (hs : f ∘ₗ s = LinearMap.id)
    (h : MeasurePreserving (fun p : (ι → ℝ) × (κ → ℝ) => p.1 + s p.2) (μ.prod volume) volume) :
    IsSliceMeasure f μ := by
  refine ⟨inferInstance, h0, fun s' hs' => ?_⟩
  have hN : f ∘ₗ (s' - s) = 0 := by rw [LinearMap.comp_sub, hs, hs', sub_self]
  have hc := (measurePreserving_add_comp f (s' - s) hN).comp h
  have hm : Measurable fun p : (ι → ℝ) × (κ → ℝ) => p.1 + s' p.2 :=
    measurable_fst.add (s'.continuous_of_finiteDimensional.measurable.comp measurable_snd)
  refine ⟨hm, ?_⟩
  refine Eq.trans ?_ hc.map_eq
  refine Measure.map_congr ?_
  filter_upwards [quasiMeasurePreserving_fst.ae h0] with p hp
  have : f (s p.2) = p.2 := LinearMap.congr_fun hs p.2
  simp [hp, this]

/-- Every surjective linear map of coordinate spaces has a slice measure. -/
theorem exists_isSliceMeasure {f : (ι → ℝ) →ₗ[ℝ] κ → ℝ} (hf : Function.Surjective f) :
    ∃ μ : Measure (ι → ℝ), IsSliceMeasure f μ := by
  obtain ⟨μ, ⟨hμ, hs⟩, -⟩ := AndersenKashaev.existsUnique_kernelMeasure f hf
  have hv : Measurable (Subtype.val : LinearMap.ker f → ι → ℝ) := measurable_subtype_coe
  obtain ⟨s, hs'⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
  refine ⟨μ.map Subtype.val, ?_⟩
  refine IsSliceMeasure.of_section ((ae_map_iff hv.aemeasurable (measurableSet_eq_fun
    f.continuous_of_finiteDimensional.measurable measurable_const)).2
      (Filter.Eventually.of_forall fun x => x.2)) hs' ?_
  have hm : Measurable fun p : (ι → ℝ) × (κ → ℝ) => p.1 + s p.2 :=
    measurable_fst.add (s.continuous_of_finiteDimensional.measurable.comp measurable_snd)
  refine ⟨hm, ?_⟩
  rw [← Measure.map_id (μ := (volume : Measure (κ → ℝ))),
    Measure.map_prod_map μ volume hv measurable_id, Measure.map_map hm (hv.prodMap measurable_id)]
  exact hs s hs'

/-- The constraint measure is the slice measure of the face forms. -/
theorem IsSliceMeasure.eq_constraintMeasure {X : OrderedTriangulation}
    (hX : Function.Surjective X.faceForms) {μ : Measure (X.Face → ℝ)}
    (hμ : IsSliceMeasure X.faceForms μ) : X.constraintMeasure = μ := by
  have := hμ.sfinite
  set s := X.faceSection with hs
  have hfs : X.faceForms ∘ₗ s = LinearMap.id := by
    rw [hs, OrderedTriangulation.faceSection, dif_pos hX]
    exact (X.faceForms.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 hX)).choose_spec
  have hL : Measurable X.faceForms := X.faceForms.continuous_of_finiteDimensional.measurable
  have hp : Measurable fun x => x - s (X.faceForms x) :=
    measurable_id.sub (s.continuous_of_finiteDimensional.measurable.comp hL)
  have h := (hμ.measurePreserving s hfs).restrict_preimage
    (hL (measurableSet_Icc (a := (0 : X.Tet → ℝ)) (b := 1)))
  have h0 : ∀ᵐ p ∂μ.prod (volume : Measure (X.Tet → ℝ)), X.faceForms p.1 = 0 :=
    quasiMeasurePreserving_fst.ae hμ.ae_eq_zero
  have hfp : ∀ᵐ p ∂μ.prod (volume : Measure (X.Tet → ℝ)),
      X.faceForms (p.1 + s p.2) = p.2 := h0.mono fun p hp0 => by
    rw [map_add, hp0, zero_add]
    exact LinearMap.congr_fun hfs p.2
  have hset : (fun p : (X.Face → ℝ) × (X.Tet → ℝ) => p.1 + s p.2) ⁻¹'
      (X.faceForms ⁻¹' Set.Icc 0 1) =ᵐ[μ.prod volume] (Set.univ ×ˢ Set.Icc 0 1) := by
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [hfp] with p hp'
    simp [hp']
  rw [OrderedTriangulation.constraintMeasure, if_pos hX, ← hs, ← h.map_eq,
    Measure.map_map hp h.measurable, Measure.restrict_congr_set hset,
    ← Measure.prod_restrict, Measure.restrict_univ]
  rw [Measure.map_congr (g := Prod.fst) ?_]
  · rw [Measure.map_fst_prod, Measure.restrict_apply_univ, Real.volume_Icc_pi]
    simp
  · refine (Measure.prod_mono le_rfl Measure.restrict_le_self).absolutelyContinuous.ae_le ?_
    filter_upwards [hfp] with p hp'
    simp [hp']

variable {O J P κ' : Type*} [Fintype O] [Fintype J] [Fintype P] [Fintype κ']

/-- **Elimination of variables.**  If the coordinates split into `o`, free ones `t` and pivots `z`
so that, after a measure preserving change of the values, the forms are `f' o` and `z + g (o, t)`,
the slice measure of `f` is that of `f'` times Lebesgue measure of `t`, with `z = -g (o, t)`. -/
theorem IsSliceMeasure.elimination {f : (ι → ℝ) →ₗ[ℝ] κ → ℝ} {f' : (O → ℝ) →ₗ[ℝ] κ' → ℝ}
    (hf' : Function.Surjective f') {μ' : Measure (O → ℝ)} (hμ' : IsSliceMeasure f' μ')
    (E : (((O → ℝ) × (J → ℝ)) × (P → ℝ)) ≃ₗ[ℝ] (ι → ℝ))
    (hE : MeasurePreserving E ((volume.prod volume).prod volume) volume)
    (T : ((κ' → ℝ) × (P → ℝ)) ≃ₗ[ℝ] (κ → ℝ)) (hT : MeasurePreserving T (volume.prod volume) volume)
    (g : ((O → ℝ) × (J → ℝ)) →ₗ[ℝ] P → ℝ)
    (hfE : ∀ o t z, f (E ((o, t), z)) = T (f' o, z + g (o, t))) :
    IsSliceMeasure f ((μ'.prod volume).map fun p => E (p, -g p)) := by
  have := hμ'.sfinite
  obtain ⟨s', hs'⟩ := f'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf')
  have hs'a : ∀ u, f' (s' u) = u := LinearMap.congr_fun hs'
  have hEc : Continuous E := E.toLinearMap.continuous_of_finiteDimensional
  have hgc : Continuous g := g.continuous_of_finiteDimensional
  have hs'c : Continuous s' := s'.continuous_of_finiteDimensional
  have hj : Measurable fun p : (O → ℝ) × (J → ℝ) => E (p, -g p) :=
    (hEc.comp (continuous_id.prodMk hgc.neg)).measurable
  let L : ((κ' → ℝ) × (P → ℝ)) →ₗ[ℝ] (ι → ℝ) :=
    E.toLinearMap ∘ₗ LinearMap.prod
      (LinearMap.prod (s' ∘ₗ LinearMap.fst ℝ _ _) 0)
      (LinearMap.snd ℝ _ _ - g ∘ₗ LinearMap.prod (s' ∘ₗ LinearMap.fst ℝ _ _) 0)
  let s : (κ → ℝ) →ₗ[ℝ] ι → ℝ := L ∘ₗ T.symm.toLinearMap
  have hsT : ∀ w, s (T w) = E ((s' w.1, 0), w.2 - g (s' w.1, 0)) := fun w => by simp [s, L]
  have hs : f ∘ₗ s = LinearMap.id := LinearMap.ext fun w => by
    obtain ⟨w, rfl⟩ := T.surjective w
    rw [LinearMap.comp_apply, hsT, hfE, hs'a, sub_add_cancel]
    simp
  refine IsSliceMeasure.of_section ((ae_map_iff hj.aemeasurable (measurableSet_eq_fun
    f.continuous_of_finiteDimensional.measurable measurable_const)).2 ?_) hs ?_
  · filter_upwards [quasiMeasurePreserving_fst.ae hμ'.ae_eq_zero] with p hp
    obtain ⟨o, t⟩ := p
    rw [hfE, neg_add_cancel]
    simp only at hp
    rw [hp]
    exact map_zero T
  -- Lebesgue measure of the coordinates, built up from the two factors
  have h1 : MeasurePreserving
      (fun q : ((O → ℝ) × (J → ℝ)) × ((κ' → ℝ) × (P → ℝ)) =>
        ((q.1.1 + s' q.2.1, q.1.2), q.2.2))
      ((μ'.prod volume).prod (volume.prod volume)) ((volume.prod volume).prod volume) := by
    have hA : MeasurePreserving
        (fun q : ((O → ℝ) × (κ' → ℝ)) × (J → ℝ) => (q.1.1 + s' q.1.2, q.2))
        ((μ'.prod volume).prod volume) (volume.prod volume) :=
      (hμ'.measurePreserving s' hs').prod (MeasurePreserving.id volume)
    have hR : MeasurePreserving
        (fun q : ((O → ℝ) × (J → ℝ)) × (κ' → ℝ) => ((q.1.1, q.2), q.1.2))
        ((μ'.prod volume).prod volume) ((μ'.prod volume).prod volume) := by
      have e1 := measurePreserving_prodAssoc μ' (volume : Measure (J → ℝ))
        (volume : Measure (κ' → ℝ))
      have e2 := (measurePreserving_prodAssoc μ' (volume : Measure (κ' → ℝ))
        (volume : Measure (J → ℝ))).symm MeasurableEquiv.prodAssoc
      exact (e2.comp ((MeasurePreserving.id μ').prod measurePreserving_swap)).comp e1
    exact ((hA.comp hR).prod (MeasurePreserving.id volume)).comp
      ((measurePreserving_prodAssoc (μ'.prod (volume : Measure (J → ℝ)))
        (volume : Measure (κ' → ℝ)) (volume : Measure (P → ℝ))).symm MeasurableEquiv.prodAssoc)
  have h2 : MeasurePreserving
      (fun q : ((O → ℝ) × (J → ℝ)) × (P → ℝ) => (q.1, q.2 + -g q.1))
      ((volume.prod volume).prod volume) ((volume.prod volume).prod volume) :=
    (MeasurePreserving.id (volume.prod volume)).skew_product
      (g := fun p z => z + -g p)
      (measurable_snd.add (hgc.neg.measurable.comp measurable_fst))
      (Filter.Eventually.of_forall fun p => (measurePreserving_add_right volume (-g p)).map_eq)
  have h3 := (hE.comp h2).comp h1
  have hjT : MeasurePreserving (Prod.map (fun p : (O → ℝ) × (J → ℝ) => E (p, -g p)) T)
      ((μ'.prod volume).prod (volume.prod volume))
      (((μ'.prod volume).map fun p => E (p, -g p)).prod volume) :=
    MeasurePreserving.prod ⟨hj, rfl⟩ hT
  have hm : Measurable fun p : (ι → ℝ) × (κ → ℝ) => p.1 + s p.2 :=
    measurable_fst.add (s.continuous_of_finiteDimensional.measurable.comp measurable_snd)
  refine ⟨hm, ?_⟩
  rw [← hjT.map_eq, Measure.map_map hm hjT.measurable, ← h3.map_eq]
  congr 1
  funext q
  obtain ⟨⟨o, t⟩, u, v⟩ := q
  simp only [Function.comp_apply, Prod.map_apply, hsT]
  rw [← map_add, Prod.mk_add_mk, Prod.mk_add_mk, add_zero]
  congr 1
  refine Prod.ext rfl ?_
  have e : (o + s' u, t) = (o, t) + (s' u, (0 : J → ℝ)) := by simp
  rw [e, map_add]
  abel_nf

end QuantumTeichmuller

end
