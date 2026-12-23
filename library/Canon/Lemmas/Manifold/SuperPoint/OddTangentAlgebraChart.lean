/-
The functions on the odd tangent bundle over a coordinate neighbourhood.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.SuperPoint.OddTangentAlgebra
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-!
# The functions on the odd tangent bundle in a chart

In the chart at `x₀` the cotangent spaces are identified with the dual of the model space, and a
family of elements of their exterior algebras becomes a map from coordinates to one finite
dimensional algebra.  On an open set inside the domain of the chart the functions on the odd
tangent bundle are exactly the families with smooth coefficients, and every map with smooth
coefficients comes from exactly one of them.

## Main definitions

* `Manifold.SuperPoint.coefficientSmoothOn A W`: the maps into a finite-dimensional algebra `A`
  with smooth coefficients on `W`.
* `Manifold.SuperPoint.chartAlgHom I x₀`: families of exterior algebra elements read in a chart.

## Main results

* `Manifold.SuperPoint.mem_oddTangentSections_iff_chart`: the characterisation in a chart.
* `Manifold.SuperPoint.existsUnique_oddTangentSection_chart`: every smooth coefficient map comes
  from exactly one function on the odd tangent bundle.
-/

open Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.SuperPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Coefficients

variable (A : Type*) [Ring A] [Algebra ℝ A] [Module.Finite ℝ A]

/-- The maps from `E` into a finite-dimensional algebra whose coefficients, that is their
compositions with linear forms, are smooth on `W`. -/
def coefficientSmoothOn (W : Set E) : Subalgebra ℝ (E → A) where
  carrier := {F | ∀ φ : A →ₗ[ℝ] ℝ, ContDiffOn ℝ ∞ (fun z => φ (F z)) W}
  add_mem' := fun {F G} hF hG φ => by
    simpa only [Pi.add_apply, map_add] using (hF φ).add (hG φ)
  algebraMap_mem' r φ := (contDiffOn_const (c := φ (algebraMap ℝ A r))).congr fun _ _ => rfl
  mul_mem' := fun {F G} hF hG φ => by
    set B := Module.finBasis ℝ A
    have h : (fun z => φ ((F * G) z)) =
        fun z => ∑ i, ∑ j, (B.coord i (F z) * B.coord j (G z)) * φ (B i * B j) := by
      funext z
      conv_lhs => rw [Pi.mul_apply, ← B.sum_repr (F z), ← B.sum_repr (G z), Finset.sum_mul_sum]
      simp only [map_sum, smul_mul_smul_comm, map_smul, smul_eq_mul, Module.Basis.coord_apply]
    rw [h]
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      ((hF (B.coord i)).mul (hG (B.coord j))).mul contDiffOn_const

variable {A}

/-- The coefficient condition only depends on the values on the open set. -/
theorem mem_coefficientSmoothOn_congr {W : Set E} {F G : E → A} (h : EqOn F G W)
    (hG : G ∈ coefficientSmoothOn A W) : F ∈ coefficientSmoothOn A W :=
  fun φ => (hG φ).congr fun _ hz => congrArg φ (h hz)

end Coefficients

variable [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The exterior algebra of the dual of a finite-dimensional space is finite-dimensional. -/
instance finite_cotangentExterior : Module.Finite ℝ (CotangentExterior E) :=
  Module.Finite.of_basis (Module.finBasis ℝ (Module.Dual ℝ E)).ExteriorAlgebra

variable (I) in
/-- The pull-back of covectors at `y` to the coordinates of the chart at `x₀`. -/
def pullCovector (x₀ y : M) : Module.Dual ℝ E →ₗ[ℝ] Module.Dual ℝ E :=
  (tangentCoordChange I x₀ y y).toLinearMap.dualMap

variable (I) in
/-- Families of exterior algebra elements read in the chart at `x₀`. -/
def chartAlgHom (x₀ : M) : (M → CotangentExterior E) →ₐ[ℝ] E → CotangentExterior E :=
  AlgHom.pi fun z => (ExteriorAlgebra.map (pullCovector I x₀ ((extChartAt I x₀).symm z))).comp
    (Pi.evalAlgHom ℝ (fun _ : M => CotangentExterior E) ((extChartAt I x₀).symm z))

omit [FiniteDimensional ℝ E] in
/-- The value of a family read in a chart. -/
theorem chartAlgHom_apply (x₀ : M) (w : M → CotangentExterior E) (z : E) :
    chartAlgHom I x₀ w z = ExteriorAlgebra.map (pullCovector I x₀ ((extChartAt I x₀).symm z))
      (w ((extChartAt I x₀).symm z)) := rfl

omit [FiniteDimensional ℝ E] in
/-- The map of exterior algebras to the coordinates of a chart is injective on the chart's
domain, with left inverse the map of the opposite change of coordinates. -/
theorem map_pullCovector_leftInverse {x₀ y : M} (hy : y ∈ (extChartAt I x₀).source)
    (w : CotangentExterior E) :
    ExteriorAlgebra.map (tangentCoordChange I y x₀ y).toLinearMap.dualMap
      (ExteriorAlgebra.map (pullCovector I x₀ y) w) = w := by
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  have h : (tangentCoordChange I y x₀ y).toLinearMap.dualMap.comp (pullCovector I x₀ y) =
      LinearMap.id := by
    ext φ v
    simp only [pullCovector, LinearMap.comp_apply, LinearMap.dualMap_apply,
      ContinuousLinearMap.coe_coe, LinearMap.id_apply]
    rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hy⟩, mem_extChartAt_source y⟩,
      tangentCoordChange_self (mem_extChartAt_source y)]
  rw [h, ExteriorAlgebra.map_id, AlgHom.id_apply]

omit [FiniteDimensional ℝ E] in
/-- The map of exterior algebras to the coordinates of a chart is surjective on the chart's
domain. -/
theorem map_pullCovector_rightInverse {x₀ y : M} (hy : y ∈ (extChartAt I x₀).source)
    (w : CotangentExterior E) :
    ExteriorAlgebra.map (pullCovector I x₀ y)
      (ExteriorAlgebra.map (tangentCoordChange I y x₀ y).toLinearMap.dualMap w) = w := by
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  have h : (pullCovector I x₀ y).comp (tangentCoordChange I y x₀ y).toLinearMap.dualMap =
      LinearMap.id := by
    ext φ v
    simp only [pullCovector, LinearMap.comp_apply, LinearMap.dualMap_apply,
      ContinuousLinearMap.coe_coe, LinearMap.id_apply]
    rw [tangentCoordChange_comp ⟨⟨hy, mem_extChartAt_source y⟩, hy⟩, tangentCoordChange_self hy]
  rw [h, ExteriorAlgebra.map_id, AlgHom.id_apply]

variable [I.Boundaryless]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- A smooth function read in a chart is smooth on the image of the chart. -/
theorem contDiffOn_comp_symm (x₀ : M) (f : C^∞⟮I, M; ℝ⟯) :
    ContDiffOn ℝ ∞ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀).target :=
  contMDiffOn_iff_contDiffOn.1 (f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))

omit [FiniteDimensional ℝ E] in
/-- The differential of a function read in a chart is the derivative of the function read in the
chart. -/
theorem pullCovector_covector (x₀ : M) {g : M → ℝ} {z : E} (hz : z ∈ (extChartAt I x₀).target)
    (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g ((extChartAt I x₀).symm z)) :
    pullCovector I x₀ ((extChartAt I x₀).symm z) (covector I g ((extChartAt I x₀).symm z)) =
      (fderiv ℝ (g ∘ (extChartAt I x₀).symm) z).toLinearMap := by
  have hsrc := (extChartAt I x₀).map_target hz
  have hsrc' : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
    rwa [← extChartAt_source (I := I)]
  have hT := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := I) hsrc'
  rw [(extChartAt I x₀).right_inv hz, ModelWithCorners.Boundaryless.range_eq_univ,
    mfderivWithin_univ] at hT
  have hd : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x₀).symm z := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := I) hz
    rwa [ModelWithCorners.Boundaryless.range_eq_univ, mdifferentiableWithinAt_univ] at h
  have h := mfderiv_comp z hg hd
  rw [mfderiv_eq_fderiv, hT] at h
  ext v
  exact (congrArg (fun L : E →L[ℝ] ℝ => L v) h).symm

/-- Generated families have smooth coefficients in every chart. -/
theorem chartAlgHom_mem_coefficientSmoothOn (x₀ : M) {σ : M → CotangentExterior E}
    (hσ : σ ∈ oddTangentGenerated I M) :
    chartAlgHom I x₀ σ ∈ coefficientSmoothOn (CotangentExterior E) (extChartAt I x₀).target := by
  have hle : oddTangentGenerated I M ≤ (coefficientSmoothOn (CotangentExterior E)
      (extChartAt I x₀).target).comap (chartAlgHom I x₀) := by
    refine Algebra.adjoin_le ?_
    rintro σ (⟨f, rfl⟩ | ⟨g, rfl⟩) φ
    · refine ((contDiffOn_comp_symm x₀ f).mul (contDiffOn_const (c := φ 1))).congr fun z _ => ?_
      show φ (ExteriorAlgebra.map (pullCovector I x₀ ((extChartAt I x₀).symm z))
        (scalarFamily (E := E) (⇑f) ((extChartAt I x₀).symm z))) = _
      simp [scalarFamily, Algebra.algebraMap_eq_smul_one]
    · set L : (E →L[ℝ] ℝ) →ₗ[ℝ] ℝ := φ ∘ₗ ExteriorAlgebra.ι ℝ ∘ₗ
        ContinuousLinearMap.coeLM ℝ
      have h1 := (contDiffOn_comp_symm x₀ g).fderiv_of_isOpen (isOpen_extChartAt_target x₀)
        (m := ∞) (by simp)
      refine (L.toContinuousLinearMap.contDiff.comp_contDiffOn h1).congr fun z hz => ?_
      show φ (ExteriorAlgebra.map (pullCovector I x₀ ((extChartAt I x₀).symm z))
        (covectorFamily I (⇑g) ((extChartAt I x₀).symm z))) = _
      rw [covectorFamily, ExteriorAlgebra.map_apply_ι,
        pullCovector_covector x₀ hz (g.contMDiff.mdifferentiable (by simp) _)]
      rfl
  exact hle hσ

variable [T2Space M]

omit [IsManifold I ∞ M] [I.Boundaryless] in
/-- A function smooth near a point agrees near it with a global smooth function. -/
theorem exists_contMDiffMap_eventuallyEq [IsManifold I ∞ M] {f : M → ℝ} {y : M}
    (hf : ∀ᶠ y' in 𝓝 y, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f y') :
    ∃ G : C^∞⟮I, M; ℝ⟯, ∀ᶠ y' in 𝓝 y, G y' = f y' := by
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) y).mem_iff.1 hf
  refine ⟨⟨fun x => b x * f x, fun x => ?_⟩, ?_⟩
  · by_cases hx : x ∈ tsupport b
    · exact b.contMDiff.contMDiffAt.mul (hb hx)
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with x' hx'
      simp [hx']
  · filter_upwards [b.eventuallyEq_one] with x hx
    show b x * f x = f x
    rw [hx, Pi.one_apply, one_mul]

/-- A family with smooth coefficients in a chart near a point agrees near it with a generated
family. -/
theorem exists_generated_eventuallyEq (x₀ : M) {W : Set E} (hW : IsOpen W)
    {w : M → CotangentExterior E}
    (hw : chartAlgHom I x₀ w ∈ coefficientSmoothOn (CotangentExterior E) W) {y : M}
    (hy : y ∈ (extChartAt I x₀).source) (hyW : extChartAt I x₀ y ∈ W) :
    ∃ σ ∈ oddTangentGenerated I M, ∀ᶠ y' in 𝓝 y, w y' = σ y' := by
  classical
  set e := extChartAt I x₀ with he
  set c := Module.finBasis ℝ (Module.Dual ℝ E)
  set B := c.ExteriorAlgebra
  have hN : ∀ᶠ y' in 𝓝 y, y' ∈ e.source ∧ e y' ∈ W :=
    Filter.Eventually.and ((isOpen_extChartAt_source x₀).mem_nhds hy)
      ((continuousAt_extChartAt' hy).eventually (hW.mem_nhds hyW))
  -- the coefficients, and functions with differentials the dual basis in the chart
  have hsmooth : ∀ (F : E → ℝ), ContDiffOn ℝ ∞ F W →
      ∀ᶠ y' in 𝓝 y, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (F ∘ e) y' := fun F hF => by
    filter_upwards [hN] with y' hy'
    exact (hF.contDiffAt (hW.mem_nhds hy'.2)).contMDiffAt.comp y'
      (contMDiffAt_extChartAt' (by rw [← extChartAt_source (I := I)]; exact hy'.1))
  choose a ha using fun s : Finset (Fin (Module.finrank ℝ (Module.Dual ℝ E))) =>
    exists_contMDiffMap_eventuallyEq (hsmooth _ (hw (B.coord s)))
  choose G hG using fun i : Fin (Module.finrank ℝ (Module.Dual ℝ E)) =>
    exists_contMDiffMap_eventuallyEq (hsmooth _
      (LinearMap.toContinuousLinearMap (c i)).contDiff.contDiffOn)
  let τ : Finset (Fin (Module.finrank ℝ (Module.Dual ℝ E))) → M → CotangentExterior E := fun s =>
    (List.ofFn fun j : Fin s.card => covectorFamily I
      (G (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofCard (n := s.card) rfl) j))).prod
  refine ⟨∑ s, scalarFamily (a s) * τ s, Subalgebra.sum_mem _ fun s _ =>
    mul_mem (scalarFamily_mem (a s)) (Subalgebra.list_prod_mem _ fun x hx => ?_), ?_⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    exact covectorFamily_mem _
  filter_upwards [hN, eventually_all.2 ha, (eventually_all.2 hG).eventually_nhds]
    with y' hy' ha' hG'
  have hinj := map_pullCovector_leftInverse (I := I) hy'.1
  rw [← hinj (w y'), ← hinj ((∑ s, scalarFamily (E := E) (a s) * τ s) y')]
  congr 1
  have hsymm : e.symm (e y') = y' := e.left_inv hy'.1
  have hF : chartAlgHom I x₀ w (e y') =
      ExteriorAlgebra.map (pullCovector I x₀ y') (w y') := by
    rw [chartAlgHom_apply, hsymm]
  have hcov : ∀ i, pullCovector I x₀ y' (covector I (G i) y') = c i := by
    intro i
    have hz : e y' ∈ e.target := e.map_source hy'.1
    have h := pullCovector_covector (I := I) x₀ (g := G i) hz
      ((G i).contMDiff.mdifferentiable (by simp) _)
    rw [hsymm] at h
    have hev : (G i ∘ e.symm) =ᶠ[𝓝 (e y')] LinearMap.toContinuousLinearMap (c i) := by
      have hsm : Tendsto e.symm (𝓝 (e y')) (𝓝 y') := by
        have h1 := ((continuousOn_extChartAt_symm x₀).continuousAt
          ((isOpen_extChartAt_target x₀).mem_nhds hz)).tendsto
        rwa [hsymm] at h1
      filter_upwards [hsm.eventually (hG'.mono fun u hu => hu i),
        (isOpen_extChartAt_target x₀).mem_nhds hz] with u hu hut
      show G i (e.symm u) = _
      rw [hu]
      exact congrArg (c i) (e.right_inv hut)
    rw [h, hev.fderiv_eq, ContinuousLinearMap.fderiv]
    rfl
  have hτ : ∀ s, ExteriorAlgebra.map (pullCovector I x₀ y') (τ s y') = B s := by
    intro s
    rw [ExteriorAlgebra.basis_apply_ofCard c (rfl : s.card = s.card)]
    simp only [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply, τ, Pi.list_prod_apply,
      List.map_ofFn, map_list_prod, Function.comp_def, covectorFamily,
      ExteriorAlgebra.map_apply_ι, hcov]
  rw [← hF, Finset.sum_apply, map_sum, ← B.sum_repr (chartAlgHom I x₀ w (e y'))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Pi.mul_apply, map_mul, hτ, scalarFamily, AlgHom.commutes, ← Algebra.smul_def, ha' s]
  rfl

/-- **The functions on the odd tangent bundle in a chart**: over an open set inside the domain
of a chart they are the families whose coefficients in the chart are smooth. -/
theorem mem_oddTangentSections_iff_chart (x₀ : M) {V : Opens M}
    (hV : (V : Set M) ⊆ (extChartAt I x₀).source) (s : V → CotangentExterior E) :
    s ∈ oddTangentSections I V ↔
      chartAlgHom I x₀ (Function.extend Subtype.val s 0) ∈ coefficientSmoothOn (CotangentExterior E)
        ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' V) := by
  set e := extChartAt I x₀ with he
  have hWo : IsOpen (e.target ∩ e.symm ⁻¹' V) :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀) V.isOpen
  constructor
  · intro hs φ
    refine hWo.contDiffOn_iff.2 fun z hz => ?_
    obtain ⟨σ, hσ, hev⟩ := hs ⟨e.symm z, hz.2⟩
    have hev' : ∀ᶠ y in 𝓝 (e.symm z), Function.extend Subtype.val s 0 y = σ y := by
      have h := V.isOpenEmbedding'.map_nhds_eq ⟨e.symm z, hz.2⟩
      rw [← h, eventually_map]
      filter_upwards [hev] with y hy
      rw [Subtype.val_injective.extend_apply]
      exact hy
    refine ((chartAlgHom_mem_coefficientSmoothOn x₀ hσ φ).contDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz.1)).congr_of_eventuallyEq ?_
    have hsm : Tendsto e.symm (𝓝 z) (𝓝 (e.symm z)) :=
      ((continuousOn_extChartAt_symm x₀).continuousAt
        ((isOpen_extChartAt_target x₀).mem_nhds hz.1)).tendsto
    filter_upwards [hsm.eventually hev'] with u hu
    show φ (chartAlgHom I x₀ (Function.extend Subtype.val s 0) u) = φ (chartAlgHom I x₀ σ u)
    rw [chartAlgHom_apply, chartAlgHom_apply, ← he, hu]
  · intro hs y
    obtain ⟨σ, hσ, hev⟩ := exists_generated_eventuallyEq x₀ hWo hs (hV y.2)
      ⟨e.map_source (hV y.2), by
        show e.symm (e y.1) ∈ (V : Set M)
        rw [e.left_inv (hV y.2)]
        exact y.2⟩
    refine ⟨σ, hσ, ?_⟩
    filter_upwards [(continuous_subtype_val.tendsto y).eventually hev] with y' hy'
    rw [Subtype.val_injective.extend_apply] at hy'
    exact hy'

/-- **Every map with smooth coefficients comes from exactly one function on the odd tangent
bundle** over an open set inside the domain of the chart. -/
theorem existsUnique_oddTangentSection_chart (x₀ : M) {V : Opens M}
    (hV : (V : Set M) ⊆ (extChartAt I x₀).source) {F : E → CotangentExterior E}
    (hF : F ∈ coefficientSmoothOn (CotangentExterior E)
      ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' V)) :
    ∃! s : oddTangentSections I V, ∀ y : V,
      ExteriorAlgebra.map (pullCovector I x₀ y) (s.1 y) = F (extChartAt I x₀ y) := by
  set e := extChartAt I x₀ with he
  set s : V → CotangentExterior E := fun y =>
    ExteriorAlgebra.map (tangentCoordChange I y.1 x₀ y.1).toLinearMap.dualMap (F (e y))
  have hs : s ∈ oddTangentSections I V := by
    refine (mem_oddTangentSections_iff_chart x₀ hV s).2
      (mem_coefficientSmoothOn_congr (fun z hz => ?_) hF)
    rw [chartAlgHom_apply, show Function.extend Subtype.val s 0 (e.symm z) = s ⟨e.symm z, hz.2⟩
      from Subtype.val_injective.extend_apply s 0 ⟨e.symm z, hz.2⟩,
      map_pullCovector_rightInverse (e.map_target hz.1)]
    exact congrArg F (e.right_inv hz.1)
  refine ⟨⟨s, hs⟩, fun y => map_pullCovector_rightInverse (hV y.2) _, fun t ht => ?_⟩
  refine Subtype.ext (funext fun y => ?_)
  rw [← map_pullCovector_leftInverse (hV y.2) (t.1 y), ht y]

end Manifold.SuperPoint
