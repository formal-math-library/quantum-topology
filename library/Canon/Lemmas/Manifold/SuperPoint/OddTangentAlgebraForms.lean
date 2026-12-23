/-
The functions on the odd tangent bundle as differential forms.
-/
import Canon.Lemmas.Analysis.AlternatingExterior
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.Manifold.DifferentialForm.OpensSheaf
import Canon.Lemmas.Manifold.SuperPoint.OddTangentAlgebraChart
import Canon.Manifold.DeRham

/-!
# The functions on the odd tangent bundle are the differential forms

A family of elements of the exterior algebras of the cotangent spaces over an open set is a
function on the odd tangent bundle if and only if its components in all degrees are smooth
forms.  On the whole manifold this identifies the algebra linearly with the forms of all degrees;
multiplication by a function is the product with the function, and multiplication by a
differential on the left is the wedge product with it.

## Main definitions

* `Manifold.SuperPoint.familyForm I s q`: the component of degree `q` of a family.
* `Manifold.SuperPoint.oddTangentFormsEquiv I M`: the linear equivalence with forms.

## Main results

* `Manifold.SuperPoint.mem_oddTangentSections_iff_smooth`: membership is smoothness of the
  components.
-/

open Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.SuperPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- An element of the exterior algebra as its forms in all degrees. -/
abbrev cotangentForms (w : CotangentExterior E) : (q : ℕ) → E [⋀^Fin q]→L[ℝ] ℝ :=
  ExteriorAlgebra.toForms (LinearEquiv.refl ℝ (Module.Dual ℝ E)) w

/-- The component of degree `q` of a family, as a form. -/
def familyForm {N : Type*} [TopologicalSpace N] [ChartedSpace H N] (s : N → CotangentExterior E)
    (q : ℕ) : (x : N) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ :=
  fun x => show E [⋀^Fin q]→L[ℝ] ℝ from cotangentForms (s x) q

variable {I} [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- The components of the restriction of a family are the restrictions of its components. -/
theorem familyForm_comp_val (V : Opens M) (w : M → CotangentExterior E) (q : ℕ) :
    familyForm I (fun y : V => w y.1) q =
      pullback I I (Subtype.val : V → M) (familyForm I w q) :=
  funext fun y => (pullback_subtypeVal_apply V (familyForm I w q) y).symm

/-- Reading a component in a chart is taking the component of the family read in the chart. -/
theorem formInChartB_familyForm (w : M → CotangentExterior E) (q : ℕ) (x₀ : M) :
    formInChartB I x₀ (familyForm I w q) =
      fun z => cotangentForms (chartAlgHom I x₀ w z) q := by
  funext z
  ext v
  rw [chartAlgHom_apply, pullCovector]
  simp only [cotangentForms]
  rw [ExteriorAlgebra.toForms_map_dualMap]
  rfl

omit [IsManifold I ∞ M] in
/-- Coefficients are smooth if and only if the forms of all degrees are. -/
theorem mem_coefficientSmoothOn_iff_forms {W : Set E} {F : E → CotangentExterior E} :
    F ∈ coefficientSmoothOn (CotangentExterior E) W ↔
      ∀ q, ContDiffOn ℝ ∞ (fun z => cotangentForms (F z) q) W := by
  set b := Module.finBasis ℝ E
  set e := LinearEquiv.refl ℝ (Module.Dual ℝ E)
  constructor
  · intro hF q
    set B := Module.finBasis ℝ (CotangentExterior E)
    have h : (fun z => cotangentForms (F z) q) =
        fun z => ∑ i, B.coord i (F z) • cotangentForms (B i) q := by
      funext z
      conv_lhs => rw [← B.sum_repr (F z)]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Module.Basis.coord_apply]
    rw [h]
    exact ContDiffOn.sum fun i _ => (hF (B.coord i)).smul contDiffOn_const
  · intro hF φ
    have h : (fun z => φ (F z)) = fun z => ∑ s : Finset (Fin (Module.finrank ℝ E)),
        cotangentForms (F z) s.card (b ∘ Set.powersetCard.ofFinEmbEquiv.symm
          (Set.powersetCard.ofCard (n := s.card) rfl)) *
            φ ((ExteriorAlgebra.dualWBasis e b).ExteriorAlgebra s) := by
      funext z
      conv_lhs => rw [← (ExteriorAlgebra.formsEquiv e b).left_inv (F z)]
      show φ (ExteriorAlgebra.ofForms e b (cotangentForms (F z))) = _
      simp only [ExteriorAlgebra.ofForms, map_sum, map_smul, smul_eq_mul]
    rw [h]
    exact ContDiffOn.sum fun s _ =>
      ((ContinuousAlternatingMap.apply ℝ E ℝ _).contDiff.comp_contDiffOn (hF s.card)).mul
        contDiffOn_const

variable [I.Boundaryless] [T2Space M]

/-- **Functions on the odd tangent bundle are the families with smooth components.** -/
theorem mem_oddTangentSections_iff_smooth {V : Opens M} {s : V → CotangentExterior E} :
    s ∈ oddTangentSections I V ↔ ∀ q, IsSmoothForm I (familyForm I s q) := by
  set S : M → CotangentExterior E := Function.extend Subtype.val s 0 with hS
  have hres : ∀ q, pullback I I (Subtype.val : V → M) (familyForm I S q) = familyForm I s q := by
    intro q
    funext y
    rw [pullback_subtypeVal_apply]
    exact congrArg (fun w => cotangentForms w q) (Subtype.val_injective.extend_apply s 0 y)
  have hchart : ∀ (y : V) (q : ℕ), formInChartB I y (familyForm I s q)
      =ᶠ[𝓝 (extChartAt I y.1 y.1)] fun z => cotangentForms (chartAlgHom I y.1 S z) q := by
    intro y q
    have h := formInChartB_pullback_subtypeVal_eventuallyEq V (familyForm I S q) y
    rw [hres, formInChartB_familyForm S q y.1, ModelWithCorners.Boundaryless.range_eq_univ,
      nhdsWithin_univ] at h
    exact h
  constructor
  · intro hs q
    refine isSmoothForm_of_forall_contDiffWithinAt fun y => ?_
    obtain ⟨σ, hσ, hev⟩ := hs y
    set z := extChartAt I y.1 y.1 with hz
    have hev' : ∀ᶠ x in 𝓝 y.1, S x = σ x := by
      rw [← V.isOpenEmbedding'.map_nhds_eq y, eventually_map]
      filter_upwards [hev] with x hx
      exact (Subtype.val_injective.extend_apply s 0 x).trans hx
    have hsm : Tendsto (extChartAt I y.1).symm (𝓝 z) (𝓝 y.1) := by
      have h1 := (continuousAt_extChartAt_symm (I := I) y.1).tendsto
      rwa [extChartAt_to_inv] at h1
    have heq : formInChartB I y (familyForm I s q) =ᶠ[𝓝 z]
        fun u => cotangentForms (chartAlgHom I y.1 σ u) q := by
      refine (hchart y q).trans ?_
      filter_upwards [hsm.eventually hev'] with u hu
      show cotangentForms (chartAlgHom I y.1 S u) q = cotangentForms (chartAlgHom I y.1 σ u) q
      rw [chartAlgHom_apply, chartAlgHom_apply, hu]
    have hsmooth : ContDiffAt ℝ ∞ (fun u => cotangentForms (chartAlgHom I y.1 σ u) q) z :=
      (mem_coefficientSmoothOn_iff_forms.1 (chartAlgHom_mem_coefficientSmoothOn y.1 hσ) q)
        |>.contDiffAt (extChartAt_target_mem_nhds (I := I) y.1)
    exact (hsmooth.congr_of_eventuallyEq heq).contDiffWithinAt
  · intro hs y
    set z := extChartAt I y.1 y.1 with hz
    set N := Module.finrank ℝ E
    have hzV : (extChartAt I y).target ∈ 𝓝 z :=
      (isOpen_extChartAt_target y).mem_nhds (mem_extChartAt_target y)
    have hall : ∀ᶠ u in 𝓝 z, u ∈ (extChartAt I y).target ∧ ∀ q : Fin (N + 1),
        formInChartB I y (familyForm I s q) u = cotangentForms (chartAlgHom I y.1 S u) q :=
      Filter.Eventually.and hzV (eventually_all.2 fun q => hchart y q)
    obtain ⟨W, hWsub, hWo, hzW⟩ := eventually_nhds_iff.1 hall
    have hmem : chartAlgHom I y.1 S ∈ coefficientSmoothOn (CotangentExterior E) W := by
      refine mem_coefficientSmoothOn_iff_forms.2 fun q => ?_
      by_cases hq : q ≤ N
      · exact ((hs q y).mono fun u hu => (hWsub u hu).1).congr fun u hu =>
          ((hWsub u hu).2 ⟨q, by omega⟩).symm
      · exact (contDiffOn_const (c := 0)).congr fun u _ =>
          ContinuousAlternatingMap.eq_zero_of_finrank_lt (not_le.1 hq) _
    obtain ⟨σ, hσ, hev⟩ := exists_generated_eventuallyEq y.1 hWo hmem
      (mem_extChartAt_source y.1) hzW
    refine ⟨σ, hσ, ?_⟩
    filter_upwards [(continuous_subtype_val.tendsto y).eventually hev] with x hx
    exact (Subtype.val_injective.extend_apply s 0 x).symm.trans hx

variable (I M) in
/-- **The functions on the odd tangent bundle are, linearly, the forms of all degrees.** -/
def oddTangentFormsEquiv :
    oddTangentSections I (⊤ : Opens M) ≃ₗ[ℝ] ((q : ℕ) → smoothForms I M q) where
  toFun s q := ⟨familyForm I (fun x : M => s.1 ⟨x, trivial⟩) q,
    isSmoothForm_iff_forall_restrict.2 fun x => ⟨⊤, trivial, by
      rw [← familyForm_comp_val]
      exact mem_oddTangentSections_iff_smooth.1 s.2 q⟩⟩
  map_add' s t := by
    funext q
    refine Subtype.ext (funext fun x => ?_)
    exact congrFun (map_add (ExteriorAlgebra.toForms (LinearEquiv.refl ℝ (Module.Dual ℝ E))) _ _) q
  map_smul' c s := by
    funext q
    refine Subtype.ext (funext fun x => ?_)
    exact congrFun (map_smul (ExteriorAlgebra.toForms (LinearEquiv.refl ℝ (Module.Dual ℝ E))) c _) q
  invFun η := ⟨fun y => (ExteriorAlgebra.formsEquiv (LinearEquiv.refl ℝ (Module.Dual ℝ E))
      (Module.finBasis ℝ E)).symm fun q => (η q).1 y.1, by
    refine mem_oddTangentSections_iff_smooth.2 fun q => ?_
    have h : familyForm I (fun y : (⊤ : Opens M) =>
        (ExteriorAlgebra.formsEquiv (LinearEquiv.refl ℝ (Module.Dual ℝ E))
          (Module.finBasis ℝ E)).symm fun q => (η q).1 y.1) q =
        pullback I I (Subtype.val : (⊤ : Opens M) → M) (η q).1 := by
      funext y
      rw [pullback_subtypeVal_apply]
      exact congrFun ((ExteriorAlgebra.formsEquiv (LinearEquiv.refl ℝ (Module.Dual ℝ E))
        (Module.finBasis ℝ E)).apply_symm_apply fun q => (η q).1 y.1) q
    rw [h]
    exact (η q).2.pullback contMDiff_subtype_val⟩
  left_inv s := Subtype.ext (funext fun y => (ExteriorAlgebra.formsEquiv
    (LinearEquiv.refl ℝ (Module.Dual ℝ E)) (Module.finBasis ℝ E)).symm_apply_apply (s.1 y))
  right_inv η := funext fun q => Subtype.ext (funext fun x =>
    congrFun ((ExteriorAlgebra.formsEquiv (LinearEquiv.refl ℝ (Module.Dual ℝ E))
      (Module.finBasis ℝ E)).apply_symm_apply fun q => (η q).1 x) q)

/-! ### Compatibility with functions and differentials -/

omit [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] in
/-- The components of a product with a scalar family. -/
theorem familyForm_scalarFamily_mul (f : M → ℝ) (w : M → CotangentExterior E) (q : ℕ) (x : M) :
    familyForm I (scalarFamily f * w) q x = f x • familyForm I w q x := by
  simp only [familyForm, cotangentForms, Pi.mul_apply, scalarFamily, ← Algebra.smul_def, map_smul,
    Pi.smul_apply]
  rfl

omit [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] in
/-- A product with a differential has no component in degree zero. -/
theorem familyForm_covectorFamily_mul_zero (g : M → ℝ) (w : M → CotangentExterior E) :
    familyForm I (covectorFamily I g * w) 0 = 0 :=
  funext fun _ => ExteriorAlgebra.toForms_ι_mul_zero _ _ _

omit [I.Boundaryless] [T2Space M] in
/-- The components of a product with a differential are wedge products with the differential. -/
theorem familyForm_covectorFamily_mul {g : M → ℝ} (hg : MDifferentiable I 𝓘(ℝ, ℝ) g)
    (w : M → CotangentExterior E) (q : ℕ) :
    familyForm I (covectorFamily I g * w) (q + 1) =
      wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (differential I g) (familyForm I w q) := by
  funext x
  ext v
  rw [wedgeOne_apply]
  show cotangentForms (ExteriorAlgebra.ι ℝ (covector I g x) * w x) (q + 1)
    (show Fin (q + 1) → E from v) = _
  rw [cotangentForms, ExteriorAlgebra.toForms_ι_mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [differential_apply (hg x), zsmul_eq_mul, mul_assoc]
  push_cast
  rfl

omit [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] in
/-- The components of the unit. -/
theorem familyForm_one_zero (x : M) :
    familyForm I (1 : M → CotangentExterior E) 0 x =
      (show E [⋀^Fin 0]→L[ℝ] ℝ from ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1) :=
  ExteriorAlgebra.toForms_one_zero _

omit [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] in
/-- The unit has no component in positive degree. -/
theorem familyForm_one_succ (q : ℕ) : familyForm I (1 : M → CotangentExterior E) (q + 1) = 0 :=
  funext fun _ => ExteriorAlgebra.toForms_one_succ _ q

end Manifold.SuperPoint
