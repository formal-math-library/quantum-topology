/-
The forms put in the place of collapsed fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.SeriesOperator
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Smooth
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge
import Canon.Lemmas.FieldTheoryResults.BVBFV.ResidualStates

/-!
# The product of a coefficient with collapsed fields

A simple operator puts the product of its coefficient with the fields it collapses in the place of
one field, or integrates it.  The product is smooth on the part and linear in the coefficient.

## Main definitions

* `QuantisationTheory.BVBFV.fieldProduct`: the product.
* `QuantisationTheory.BVBFV.collapsedValue`: the value of a functional on it and the other variables.

## Main results

* `QuantisationTheory.BVBFV.fieldProduct_mem_sideForms`: it is smooth on the part.
* `QuantisationTheory.BVBFV.collapsedValue_add`, `QuantisationTheory.BVBFV.collapsedValue_smul`: the
  value is linear in it.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

variable (n N) in
/-- A form of any degree on `N`. -/
abbrev GradedForm : Type :=
  Σ k : ℕ, (y : N) → TangentSpace (𝓡 n) y [⋀^Fin k]→L[ℝ] ℝ

/-- The form at a point. -/
def GradedForm.at' (γ : GradedForm n N) (y : N) : HomForm (EuclideanSpace ℝ (Fin n)) :=
  ⟨γ.1, γ.2 y⟩

omit [IsManifold (𝓡 n) ∞ N] in
/-- Forms are given by their values on the vectors of the model space. -/
theorem form_ext {q : ℕ} {σ τ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ}
    (h : ∀ (y : N) (v : Fin q → EuclideanSpace ℝ (Fin n)), σ y v = τ y v) : σ = τ :=
  funext fun y => ContinuousAlternatingMap.ext fun v => h y v

/-- The product of forms, in a given degree. -/
def formProduct (l : List (GradedForm n N)) (q : ℕ) :
    (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ :=
  fun y => show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from
    wedgeForm q (l.map fun γ => γ.at' y)

/-- The field of a variable as a form; zero for a residual one. -/
def variableField : (compositeSpace n N ι ρ aPart deg).Point → GradedForm n N
  | ⟨Sum.inl _, _⟩ => ⟨0, 0⟩
  | ⟨Sum.inr (_, _, q), α⟩ => ⟨q, α.1⟩

theorem variableField_at (x : (compositeSpace n N ι ρ aPart deg).Point) (y : N) :
    (variableField x).at' y = variableForm x y := by
  rcases x with ⟨r | ⟨inA, I, q⟩, α⟩ <;> rfl

/-- The form degree of a variable. -/
def fieldDegree (x : (compositeSpace n N ι ρ aPart deg).Point) : ℕ :=
  x.1.elim (fun _ => 0) fun c => c.2.2

theorem variableField_fst (x : (compositeSpace n N ι ρ aPart deg).Point) :
    (variableField x).1 = fieldDegree x := by
  rcases x with ⟨r | ⟨inA, I, q⟩, α⟩ <;> rfl

/-- The product of a form with the fields of the variables `S`. -/
def fieldProduct (γ : GradedForm n N) (S : List (compositeSpace n N ι ρ aPart deg).Point)
    (q : ℕ) : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ :=
  formProduct (γ :: S.map variableField) q

theorem fieldProduct_apply (γ : GradedForm n N)
    (S : List (compositeSpace n N ι ρ aPart deg).Point) (q : ℕ) (y : N)
    (v : Fin q → EuclideanSpace ℝ (Fin n)) :
    fieldProduct γ S q y v = wedgeValue (γ.at' y :: S.map fun x => variableForm x y) v := by
  show wedgeForm q ((γ :: S.map variableField).map fun δ => δ.at' y) v = _
  rw [wedgeForm_apply]
  simp [Function.comp_def, variableField_at]

/-- All variables are composite fields on the part `inA`. -/
def OnPart (inA : Bool) (S : List (compositeSpace n N ι ρ aPart deg).Point) : Prop :=
  ∀ x ∈ S, ∃ I, CompositeIndex.block? x.1 = some (inA, I)

/-- A product of smooth forms is smooth. -/
theorem isSmoothForm_formProduct :
    ∀ (l : List (GradedForm n N)), (∀ γ ∈ l, Manifold.IsSmoothForm (𝓡 n) γ.2) → ∀ q,
      Manifold.IsSmoothForm (𝓡 n) (formProduct l q) := by
  intro l
  induction l with
  | nil =>
    intro _ q
    by_cases hq : q = 0
    · subst hq
      have e : formProduct ([] : List (GradedForm n N)) 0 = fun y : N =>
          ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 n) y) (Fin 0) (1 : ℝ) := by
        refine form_ext fun y v => ?_
        show wedgeForm 0 [] v = _
        rw [wedgeForm_apply]
        rfl
      rw [e]
      exact (Manifold.isSmoothForm_constOfIsEmpty_iff _).2 fun y => contMDiffAt_const
    · have e : formProduct ([] : List (GradedForm n N)) q = 0 := by
        refine form_ext fun y v => ?_
        show wedgeForm q [] v = _
        rw [wedgeForm_apply, wedgeValue_of_degreeSum_ne fun h => hq h.symm]
        rfl
      exact e ▸ Manifold.isSmoothForm_zero
  | cons γ l ih =>
    intro h q
    set d := (l.map Sigma.fst).sum
    have hd : ∀ y, degreeSum (l.map fun δ => δ.at' y) = d := fun y => by
      simp only [d]
      clear h ih
      induction l with
      | nil => rfl
      | cons δ l ih => simp only [List.map_cons, degreeSum, List.sum_cons, ← ih]; rfl
    by_cases hq : γ.1 + d = q
    · subst hq
      have e : formProduct (γ :: l) (γ.1 + d) =
          Manifold.wedgeForms γ.2 (formProduct l d) := by
        refine form_ext fun y v => ?_
        show wedgeForm _ (γ.at' y :: _) v = _
        rw [wedgeForm_apply]
        exact wedgeValue_cons_wedgeForm (γ.at' y) _ (hd y) rfl v
      rw [e]
      exact Manifold.WedgeAlgebra.isSmoothForm_wedgeForms (h γ List.mem_cons_self)
        (ih (fun δ hδ => h δ (List.mem_cons_of_mem _ hδ)) d)
    · have e : formProduct (γ :: l) q = 0 := by
        refine form_ext fun y v => ?_
        show wedgeForm q (γ.at' y :: _) v = _
        rw [wedgeForm_apply, wedgeValue_of_degreeSum_ne fun h' => hq ?_]
        · rfl
        · rw [← h', ← hd y]
          simp [degreeSum, GradedForm.at']
      exact e ▸ Manifold.isSmoothForm_zero

/-- The field of a variable on a part is smooth. -/
theorem isSmoothForm_variableField (x : (compositeSpace n N ι ρ aPart deg).Point) :
    Manifold.IsSmoothForm (𝓡 n) (variableField x).2 := by
  rcases x with ⟨r | ⟨inA, I, q⟩, α⟩
  · exact Manifold.isSmoothForm_zero
  · exact α.2.1

/-- **The product is smooth on the part of the coefficient.** -/
theorem fieldProduct_mem_sideForms {inA : Bool} {γ : GradedForm n N}
    (hγ : γ.2 ∈ sideForms n N (bif inA then aPart else aPartᶜ) γ.1)
    (S : List (compositeSpace n N ι ρ aPart deg).Point) (q : ℕ) :
    fieldProduct γ S q ∈ sideForms n N (bif inA then aPart else aPartᶜ) q := by
  refine ⟨isSmoothForm_formProduct _ (fun δ hδ => ?_) q, fun y hy => ?_⟩
  · rcases List.mem_cons.1 hδ with rfl | hδ
    · exact hγ.1
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hδ
      exact isSmoothForm_variableField x
  · refine ContinuousAlternatingMap.ext fun v => ?_
    refine (fieldProduct_apply γ S q y (v : Fin q → EuclideanSpace ℝ (Fin n))).trans
      (wedgeValue_eq_zero_of_mem (q := γ.1) ?_ _)
    rw [GradedForm.at', hγ.2 y hy]
    exact List.mem_cons_self

/-- A vanishing coefficient gives a vanishing product. -/
theorem fieldProduct_zero (k : ℕ) (S : List (compositeSpace n N ι ρ aPart deg).Point) (q : ℕ) :
    fieldProduct (⟨k, 0⟩ : GradedForm n N) S q = 0 := by
  refine form_ext fun y v => ?_
  exact (fieldProduct_apply _ S q y v).trans (wedgeValue_eq_zero_of_mem List.mem_cons_self v)

/-- Multiples of the coefficient. -/
theorem fieldProduct_smul (γ : GradedForm n N) (c : ℝ)
    (S : List (compositeSpace n N ι ρ aPart deg).Point) (q : ℕ) :
    fieldProduct ⟨γ.1, c • γ.2⟩ S q = c • fieldProduct γ S q := by
  refine form_ext fun y v => ?_
  refine (fieldProduct_apply _ S q y v).trans (Eq.trans ?_
    (congrArg (c * ·) (fieldProduct_apply γ S q y v)).symm)
  exact wedgeValue_smul [] (S.map fun x => variableForm x y) c (γ.2 y) v

variable [T2Space N] [CompactSpace N] {oN : Manifold.Orientation (𝓡 n) N}
  {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}

/-- The value on the form `σ` put in the place of one field of the word `J`, or on its integral for
the empty word, and on the other variables. -/
def collapsedValue (oN : Manifold.Orientation (𝓡 n) N) (inA : Bool) (J : List ι) {q : ℕ}
    (σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ)
    (F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ)
    (rest : List (compositeSpace n N ι ρ aPart deg).Point) : LaurentSeries ℂ :=
  if hJ : J ≠ [] then
    if hσ : σ ∈ sideForms n N (bif inA then aPart else aPartᶜ) q then
      F (⟨Sum.inr (inA, ⟨J, hJ⟩, q), (⟨σ, hσ⟩ :
        sideForms n N (bif inA then aPart else aPartᶜ) q)⟩ :: rest)
    else 0
  else ((Manifold.integral (𝓡 n) oN σ : ℝ) : ℂ) • F rest

/-- A substituted value is the value on the product. -/
theorem substitutedValue_eq_collapsedValue (inA : Bool) (J : List ι) {k : ℕ}
    (L : (y : N) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ)
    (S : List (compositeSpace n N ι ρ aPart deg).Point) (q : ℕ)
    (rest : List (compositeSpace n N ι ρ aPart deg).Point) :
    substitutedValue oN inA J L S q F rest =
      collapsedValue oN inA J (fieldProduct ⟨k, L⟩ S q) F rest := by
  have e : (fun y => show TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ from
      show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from
        formOfValues fun v => wedgeValue (⟨k, L y⟩ :: S.map fun x => variableForm x y) v) =
      fieldProduct ⟨k, L⟩ S q :=
    funext fun y => formOfValues_eq _ fun v => fieldProduct_apply ⟨k, L⟩ S q y v
  unfold substitutedValue collapsedValue
  simp only
  simp only [e]

/-- The zero form gives zero. -/
theorem collapsedValue_zero
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (inA : Bool) (J : List ι) (q : ℕ)
    (rest : List (compositeSpace n N ι ρ aPart deg).Point) :
    collapsedValue oN inA J (0 : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) F rest = 0 := by
  unfold collapsedValue
  split_ifs with hJ hσ
  · exact ResidualStates.map_zero_vector hF [] rest (Sum.inr (inA, ⟨J, hJ⟩, q))
  · rfl
  · by_cases hq : q = finrank ℝ (EuclideanSpace ℝ (Fin n))
    · rw [← zero_smul ℝ (0 : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ),
        Manifold.LocalCohomology.integral_smul_form _ _ _ hq]
      ext
      simp
    · have hq' : q ≠ n := fun h => hq (h.trans finrank_euclideanSpace_fin.symm)
      ext
      simp [Manifold.integral, hq']

/-- The value is additive in the form. -/
theorem collapsedValue_add
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (inA : Bool) (J : List ι) {q : ℕ} {σ σ' : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ}
    (hσ : σ ∈ sideForms n N (bif inA then aPart else aPartᶜ) q)
    (hσ' : σ' ∈ sideForms n N (bif inA then aPart else aPartᶜ) q)
    (rest : List (compositeSpace n N ι ρ aPart deg).Point) :
    collapsedValue oN inA J (σ + σ') F rest =
      collapsedValue oN inA J σ F rest + collapsedValue oN inA J σ' F rest := by
  unfold collapsedValue
  by_cases hJ : J ≠ []
  · simp only [dif_pos hJ, dif_pos (Submodule.add_mem _ hσ hσ'), dif_pos hσ, dif_pos hσ']
    exact hF.1 [] rest (Sum.inr (inA, ⟨J, hJ⟩, q)) ⟨σ, hσ⟩ ⟨σ', hσ'⟩
  · simp only [dif_neg hJ, ← add_smul]
    refine congrArg (fun z : ℂ => z • F rest) ?_
    by_cases hq : q = finrank ℝ (EuclideanSpace ℝ (Fin n))
    · rw [show σ + σ' = fun y => σ y + σ' y from rfl,
        Manifold.integral_add_of_continuousInCharts (𝓡 n) _ hσ.1.continuousInCharts
          hσ'.1.continuousInCharts hq, Complex.ofReal_add]
    · have hq' : q ≠ n := fun h => hq (h.trans finrank_euclideanSpace_fin.symm)
      simp [Manifold.integral, hq']

/-- The value is homogeneous in the form. -/
theorem collapsedValue_smul
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (inA : Bool) (J : List ι) {q : ℕ} {σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ}
    (hσ : σ ∈ sideForms n N (bif inA then aPart else aPartᶜ) q) (c : ℝ)
    (rest : List (compositeSpace n N ι ρ aPart deg).Point) :
    collapsedValue oN inA J (c • σ) F rest = (c : ℂ) • collapsedValue oN inA J σ F rest := by
  unfold collapsedValue
  by_cases hJ : J ≠ []
  · simp only [dif_pos hJ, dif_pos (Submodule.smul_mem _ c hσ), dif_pos hσ]
    refine (hF.2.1 [] rest (Sum.inr (inA, ⟨J, hJ⟩, q)) c ⟨σ, hσ⟩).trans ?_
    rw [Algebra.smul_def, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply]
    ext e
    simp
  · simp only [dif_neg hJ, smul_smul]
    refine congrArg (fun z : ℂ => z • F rest) ?_
    by_cases hq : q = finrank ℝ (EuclideanSpace ℝ (Fin n))
    · rw [Manifold.LocalCohomology.integral_smul_form _ _ _ hq, Complex.ofReal_mul]
    · have hq' : q ≠ n := fun h => hq (h.trans finrank_euclideanSpace_fin.symm)
      simp [Manifold.integral, hq']

end QuantisationTheory.BVBFV
