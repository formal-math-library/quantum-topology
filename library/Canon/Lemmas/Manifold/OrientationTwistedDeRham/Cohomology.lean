/-
The cohomology of the forms with values in the orientation lines of a vector bundle: closed and
exact forms, vanishing in negative degrees and above the dimension, and the comparison with de
Rham cohomology for a bundle with a global linear chart.
-/
import Canon.Lemmas.Manifold.OrientationTwistedDeRham.Chart
import Canon.Manifold.DeRham

/-!
# Closed and exact forms with values in the orientation lines

The closed forms of non-negative degree are the smooth forms whose twisted exterior derivative
vanishes, and the exact forms of positive degree are the twisted exterior derivatives of smooth
forms.  The cohomology vanishes in negative degrees and in degrees above the dimension.

A linear chart of `V` whose base set is the whole manifold (a global frame) identifies the
forms with values in the orientation lines with the real forms, smooth forms with smooth forms
and the twisted exterior derivative with the exterior derivative; so it identifies the
cohomology in degree `m ≥ 0` with the de Rham cohomology of the manifold in degree `m`.
-/

open Module Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

section GlobalChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] {k n : ℕ} {e : Trivialization (Fin n → ℝ) (π F V)}

/-- At a point of the base set of a linear chart, the value of a form with values in the
orientation lines is determined by the value of its real form in the chart. -/
theorem eq_of_orientationFormInChart_eq (he : IsLinearChart F V e) {x : M} (hx : x ∈ e.baseSet)
    {σ τ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] orientationLine (V x)}
    (h : orientationFormInChart I he σ x = orientationFormInChart I he τ x) : σ x = τ x := by
  rw [orientationFormInChart_of_mem I he σ hx, orientationFormInChart_of_mem I he τ hx] at h
  refine ContinuousAlternatingMap.ext fun v => ?_
  exact (orientationLine.evalCLE (he.frameAt hx)).injective
    (congrArg (fun a : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ => a v) h)

/-- In a linear chart whose base set is everything, a form with values in the orientation
lines is determined by its real form. -/
theorem orientationFormInChart_injective (he : IsLinearChart F V e) (hbase : e.baseSet = univ) :
    Function.Injective (orientationFormInChart I (k := k) he) := fun _ _ h =>
  funext fun x => eq_of_orientationFormInChart_eq I he (hbase ▸ mem_univ x) (congrFun h x)

/-- In a linear chart whose base set is everything, every real form is the real form of a form
with values in the orientation lines. -/
theorem exists_orientationFormInChart_eq (he : IsLinearChart F V e) (hbase : e.baseSet = univ)
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    ∃ σ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] orientationLine (V x),
      orientationFormInChart I he σ = η := by
  refine ⟨fun x => ((orientationLine.evalCLE (he.frameAt (hbase ▸ mem_univ x))).symm :
    ℝ →L[ℝ] orientationLine (V x)).compContinuousAlternatingMap (η x), ?_⟩
  funext x
  rw [orientationFormInChart_of_mem I he _ (hbase ▸ mem_univ x)]
  refine ContinuousAlternatingMap.ext fun v => ?_
  exact (orientationLine.evalCLE _).apply_symm_apply _

variable [IsManifold I ∞ M]

/-- In a linear chart whose base set is everything, a form with values in the orientation
lines is smooth exactly when its real form is. -/
theorem isSmoothOrientationForm_iff_isSmoothForm (he : IsLinearChart F V e)
    (hbase : e.baseSet = univ)
    {σ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] orientationLine (V x)} :
    IsSmoothOrientationForm I F σ ↔ IsSmoothForm I (orientationFormInChart I he σ) := by
  constructor
  · intro h
    exact isSmoothForm_of_forall_contDiffWithinAt fun x => h n e he x (hbase ▸ mem_univ x)
  · intro h n' e' he' x hx'
    exact contDiffWithinAt_formInChart_orientationFormInChart I he he'
      ⟨hbase ▸ mem_univ x, hx'⟩ (h.contDiffWithinAt x)

end GlobalChart

section VectorBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (V : M → Type*) [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V] {k n : ℕ} {m : ℤ} {e : Trivialization (Fin n → ℝ) (π F V)}

/-- The closed forms of non-negative degree are the smooth forms whose twisted exterior
derivative vanishes. -/
theorem mem_closedOrientationForms_iff (hm : 0 ≤ m)
    {σ : (x : M) → TangentSpace I x [⋀^Fin m.toNat]→L[ℝ] orientationLine (V x)} :
    σ ∈ closedOrientationForms I F V m ↔
      IsSmoothOrientationForm I F σ ∧ orientationExtDeriv I F V σ = 0 := by
  unfold closedOrientationForms
  rw [if_pos hm, Submodule.mem_map]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨τ.2, LinearMap.mem_ker.1 hτ⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨σ, h₁⟩, LinearMap.mem_ker.2 h₂, rfl⟩

/-- In negative degrees only the zero form is closed. -/
theorem closedOrientationForms_eq_bot (hm : m < 0) : closedOrientationForms I F V m = ⊥ :=
  if_neg (not_le.2 hm)

/-- The exact forms of positive degree are the twisted exterior derivatives of the smooth
forms. -/
theorem mem_exactOrientationForms_succ_iff
    {σ : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] orientationLine (V x)} :
    σ ∈ exactOrientationForms I F V (k + 1) ↔
      ∃ ζ, IsSmoothOrientationForm I F ζ ∧ orientationExtDeriv I F V ζ = σ := by
  constructor
  · rintro ⟨ζ, rfl⟩
    exact ⟨ζ.1, ζ.2, rfl⟩
  · rintro ⟨ζ, hζ, rfl⟩
    exact ⟨⟨ζ, hζ⟩, rfl⟩

/-- The cohomology vanishes in negative degrees. -/
theorem subsingleton_orientationFormCohomology_of_neg (hm : m < 0) :
    Subsingleton (orientationFormCohomology I F V m) := by
  have hsub : Subsingleton (closedOrientationForms I F V m) := ⟨fun a b => by
    have ha := (Submodule.mem_bot ℝ).1 ((closedOrientationForms_eq_bot I F V hm).le a.2)
    have hb := (Submodule.mem_bot ℝ).1 ((closedOrientationForms_eq_bot I F V hm).le b.2)
    exact Subtype.ext (ha.trans hb.symm)⟩
  exact (Submodule.Quotient.mk_surjective _).subsingleton

/-- The cohomology vanishes in degrees above the dimension of the manifold. -/
theorem subsingleton_orientationFormCohomology_of_finrank_lt [FiniteDimensional ℝ E]
    (hm : (finrank ℝ E : ℤ) < m) : Subsingleton (orientationFormCohomology I F V m) := by
  have hk : finrank ℝ E < m.toNat := by omega
  have hzero : ∀ σ : (x : M) → TangentSpace I x [⋀^Fin m.toNat]→L[ℝ] orientationLine (V x),
      σ = 0 := fun σ => by
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
    have hdep : ¬ LinearIndependent ℝ v := fun h => by
      have h' : Fintype.card (Fin m.toNat) ≤ finrank ℝ (TangentSpace I x) :=
        h.fintype_card_le_finrank
      have h'' : finrank ℝ (TangentSpace I x) = finrank ℝ E := rfl
      rw [Fintype.card_fin] at h'
      omega
    exact (σ x).toAlternatingMap.map_linearDependent v hdep
  have hsub : Subsingleton (closedOrientationForms I F V m) :=
    ⟨fun a b => Subtype.ext ((hzero a.1).trans (hzero b.1).symm)⟩
  exact (Submodule.Quotient.mk_surjective _).subsingleton

/-- In a linear chart whose base set is everything, the real form of the twisted exterior
derivative is the exterior derivative of the real form. -/
theorem orientationFormInChart_orientationExtDeriv_of_baseSet_eq_univ
    (he : IsLinearChart F V e) (hbase : e.baseSet = univ)
    (σ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] orientationLine (V x)) :
    orientationFormInChart I he (orientationExtDeriv I F V σ) =
      extDeriv I (orientationFormInChart I he σ) :=
  funext fun x => orientationFormInChart_orientationExtDeriv I F V he σ (hbase ▸ mem_univ x)

/-- In a linear chart whose base set is everything, a form with values in the orientation
lines is exact exactly when its real form is. -/
theorem mem_exactOrientationForms_iff_of_baseSet_eq_univ (he : IsLinearChart F V e)
    (hbase : e.baseSet = univ) :
    ∀ (k : ℕ) (σ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] orientationLine (V x)),
      σ ∈ exactOrientationForms I F V k ↔ orientationFormInChart I he σ ∈ exactForms I M k
  | 0, σ => by
    show σ ∈ (⊥ : Submodule ℝ _) ↔ orientationFormInChart I he σ ∈ (⊥ : Submodule ℝ _)
    rw [Submodule.mem_bot, Submodule.mem_bot]
    constructor
    · rintro rfl
      exact orientationFormInChart_zero I he
    · intro h
      exact orientationFormInChart_injective I he hbase
        (h.trans (orientationFormInChart_zero I he).symm)
  | k + 1, σ => by
    rw [mem_exactOrientationForms_succ_iff]
    constructor
    · rintro ⟨ζ, hζ, rfl⟩
      exact ⟨⟨orientationFormInChart I he ζ,
        (isSmoothOrientationForm_iff_isSmoothForm I he hbase).1 hζ⟩,
        (orientationFormInChart_orientationExtDeriv_of_baseSet_eq_univ I F V he hbase ζ).symm⟩
    · rintro ⟨ξ, hξ⟩
      obtain ⟨ζ, hζ⟩ := exists_orientationFormInChart_eq I he hbase ξ.1
      refine ⟨ζ, (isSmoothOrientationForm_iff_isSmoothForm I he hbase).2 (hζ ▸ ξ.2),
        orientationFormInChart_injective I he hbase ?_⟩
      rw [orientationFormInChart_orientationExtDeriv_of_baseSet_eq_univ I F V he hbase, hζ]
      exact hξ

/-- For a vector bundle with a linear chart whose base set is everything, the cohomology of the
forms with values in the orientation lines, in a degree `m ≥ 0`, is the de Rham cohomology of
the manifold in degree `m`: the class of a closed form corresponds to the class of its real
form in the chart. -/
theorem exists_orientationFormCohomology_equiv_deRham (he : IsLinearChart F V e)
    (hbase : e.baseSet = univ) (hm : 0 ≤ m) :
    ∃ φ : orientationFormCohomology I F V m ≃ₗ[ℝ] deRhamCohomology I M m.toNat,
      ∀ σ : closedOrientationForms I F V m, ∃ η : LinearMap.ker (extDerivLinear I M m.toNat),
        η.1.1 = orientationFormInChart I he σ.1 ∧
          φ (Submodule.Quotient.mk σ) = Submodule.Quotient.mk η := by
  let Φ : ((x : M) → TangentSpace I x [⋀^Fin m.toNat]→L[ℝ] orientationLine (V x)) →ₗ[ℝ]
      ((x : M) → TangentSpace I x [⋀^Fin m.toNat]→L[ℝ] ℝ) :=
    { toFun := orientationFormInChart I he
      map_add' := orientationFormInChart_add I he
      map_smul' := orientationFormInChart_smul I he }
  have h₁ : ∀ σ : closedOrientationForms I F V m,
      (Φ ∘ₗ (closedOrientationForms I F V m).subtype) σ ∈ smoothForms I M m.toNat := fun σ =>
    (isSmoothOrientationForm_iff_isSmoothForm I he hbase).1
      ((mem_closedOrientationForms_iff I F V hm).1 σ.2).1
  let f₁ : closedOrientationForms I F V m →ₗ[ℝ] smoothForms I M m.toNat :=
    (Φ ∘ₗ (closedOrientationForms I F V m).subtype).codRestrict _ h₁
  have h₂ : ∀ σ, f₁ σ ∈ LinearMap.ker (extDerivLinear I M m.toNat) := fun σ => by
    rw [LinearMap.mem_ker]
    show extDeriv I (orientationFormInChart I he σ.1) = 0
    rw [← orientationFormInChart_orientationExtDeriv_of_baseSet_eq_univ I F V he hbase,
      ((mem_closedOrientationForms_iff I F V hm).1 σ.2).2, orientationFormInChart_zero]
  let f : closedOrientationForms I F V m →ₗ[ℝ] LinearMap.ker (extDerivLinear I M m.toNat) :=
    f₁.codRestrict _ h₂
  have hf : ∀ σ, (f σ).1.1 = orientationFormInChart I he σ.1 := fun _ => rfl
  have hinj : Function.Injective f := fun σ τ h =>
    Subtype.ext (orientationFormInChart_injective I he hbase (by rw [← hf, ← hf, h]))
  have hsurj : Function.Surjective f := fun η => by
    obtain ⟨σ, hσ⟩ := exists_orientationFormInChart_eq I he hbase η.1.1
    have hσs : IsSmoothOrientationForm I F σ :=
      (isSmoothOrientationForm_iff_isSmoothForm I he hbase).2 (hσ ▸ η.1.2)
    have hσd : orientationExtDeriv I F V σ = 0 :=
      orientationFormInChart_injective I he hbase (by
        rw [orientationFormInChart_orientationExtDeriv_of_baseSet_eq_univ I F V he hbase, hσ,
          orientationFormInChart_zero]
        exact LinearMap.mem_ker.1 η.2)
    exact ⟨⟨σ, (mem_closedOrientationForms_iff I F V hm).2 ⟨hσs, hσd⟩⟩,
      Subtype.ext (Subtype.ext hσ)⟩
  refine ⟨Submodule.Quotient.equiv _ _ (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩) ?_,
    fun σ => ⟨f σ, rfl, rfl⟩⟩
  ext η
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact (mem_exactOrientationForms_iff_of_baseSet_eq_univ I F V he hbase _ σ.1).1 hσ
  · intro hη
    obtain ⟨σ, rfl⟩ := hsurj η
    exact ⟨σ, (mem_exactOrientationForms_iff_of_baseSet_eq_univ I F V he hbase _ σ.1).2 hη, rfl⟩

/-- For a vector bundle with a linear chart whose base set is everything, the cohomology of the
forms with values in the orientation lines, in a degree `m ≥ 0`, is isomorphic to the de Rham
cohomology of the manifold in degree `m`. -/
theorem nonempty_orientationFormCohomology_equiv_deRham (he : IsLinearChart F V e)
    (hbase : e.baseSet = univ) (hm : 0 ≤ m) :
    Nonempty (orientationFormCohomology I F V m ≃ₗ[ℝ] deRhamCohomology I M m.toNat) :=
  let ⟨φ, _⟩ := exists_orientationFormCohomology_equiv_deRham I F V he hbase hm
  ⟨φ⟩

end VectorBundle

end Manifold
