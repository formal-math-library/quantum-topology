/-
Integrals of wedge products of closed two-forms on a closed four-manifold.
-/
import Canon.Lemmas.Manifold.Integral.InteriorStokes
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Integrals of top forms and exact forms

The integral of a top-degree form on a closed manifold is linear on smooth forms, and on a closed
four-manifold the integral of the wedge of two closed two-forms does not change when exact forms
are added.

## Main results

* `CechDeRham.integral_add_smul`: linearity.
* `CechDeRham.integral_wedgeForms_congr`: invariance under exact forms.
-/

open Set Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace CechDeRham

open Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  (o : Orientation (𝓡 n) M)

/-- The integral is linear on smooth top-degree forms. -/
theorem integral_add_smul {α β : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin n]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓡 n) α) (hβ : IsSmoothForm (𝓡 n) β) (r : ℝ) :
    integral (𝓡 n) o (α + r • β) = integral (𝓡 n) o α + r * integral (𝓡 n) o β := by
  have hn : n = finrank ℝ (EuclideanSpace ℝ (Fin n)) := finrank_euclideanSpace_fin.symm
  have hadd := integral_add_of_continuousInCharts (𝓡 n) o hα.continuousInCharts
    ((hβ.const_smul r).continuousInCharts) hn
  refine hadd.trans (congrArg _ ?_)
  unfold Manifold.integral
  rw [dif_pos hn, dif_pos hn, ← smul_eq_mul, smul_finsum]
  refine finsum_congr fun c => ?_
  rw [← MeasureTheory.integral_smul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  exact smul_comm _ r _

/-- The integral is additive on smooth top-degree forms. -/
theorem integral_add {α β : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin n]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓡 n) α) (hβ : IsSmoothForm (𝓡 n) β) :
    integral (𝓡 n) o (α + β) = integral (𝓡 n) o α + integral (𝓡 n) o β := by
  simpa using integral_add_smul o hα hβ 1

/-- The integral of zero vanishes. -/
theorem integral_zero :
    integral (𝓡 n) o (0 : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin n]→L[ℝ] ℝ) = 0 := by
  have h := integral_add o (n := n) (α := 0) (β := 0) isSmoothForm_zero isSmoothForm_zero
  simpa using h

/-- The integral commutes with multiples of smooth top-degree forms. -/
theorem integral_smul {α : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin n]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓡 n) α) (r : ℝ) :
    integral (𝓡 n) o (r • α) = r * integral (𝓡 n) o α := by
  simpa [integral_zero] using integral_add_smul o (α := 0) isSmoothForm_zero hα r

/-- The integral commutes with finite sums of smooth top-degree forms. -/
theorem integral_sum {ι : Type*} (s : Finset ι)
    {F : ι → (x : M) → TangentSpace (𝓡 n) x [⋀^Fin n]→L[ℝ] ℝ}
    (hF : ∀ i ∈ s, IsSmoothForm (𝓡 n) (F i)) :
    integral (𝓡 n) o (∑ i ∈ s, F i) = ∑ i ∈ s, integral (𝓡 n) o (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integral_zero o
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, IsSmoothForm (𝓡 n) (F j) := fun j hj => hF j (Finset.mem_insert_of_mem hj)
    have hsum : IsSmoothForm (𝓡 n) (∑ j ∈ s, F j) :=
      Finset.sum_induction F (fun a => IsSmoothForm (𝓡 n) a)
        (fun _ _ ha hb => IsSmoothForm.add ha hb) isSmoothForm_zero hs
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      integral_add o (hF i (Finset.mem_insert_self _ _)) hsum, ih hs]

section FourManifold

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
  (o : Orientation (𝓡 4) M)
  {α β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
  {γ : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The wedge product is additive on the left. -/
private theorem wedgeForms_add_left {p q : ℕ}
    (a a' : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin p]→L[ℝ] ℝ)
    (b : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin q]→L[ℝ] ℝ) :
    wedgeForms (a + a') b = wedgeForms a b + wedgeForms a' b := by
  obtain ⟨B, hB⟩ := WedgeAlgebra.exists_continuousBilinear_wedgeAt
    (E := EuclideanSpace ℝ (Fin 4)) (A := ℝ) (p := p) (q := q)
  funext x
  have h := B.map_add₂ (a x) (a' x) (b x)
  exact (hB (a x + a' x) (b x)).symm.trans (h.trans (congrArg₂
    (fun (s t : EuclideanSpace ℝ (Fin 4) [⋀^Fin (p + q)]→L[ℝ] ℝ) => s + t)
    (hB (a x) (b x)) (hB (a' x) (b x))))

/-- The wedge product is additive on the right. -/
private theorem wedgeForms_add_right {p q : ℕ}
    (a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin p]→L[ℝ] ℝ)
    (b b' : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin q]→L[ℝ] ℝ) :
    wedgeForms a (b + b') = wedgeForms a b + wedgeForms a b' := by
  obtain ⟨B, hB⟩ := WedgeAlgebra.exists_continuousBilinear_wedgeAt
    (E := EuclideanSpace ℝ (Fin 4)) (A := ℝ) (p := p) (q := q)
  funext x
  have h := (B (a x)).map_add (b x) (b' x)
  exact (hB (a x) (b x + b' x)).symm.trans (h.trans (congrArg₂
    (fun (s t : EuclideanSpace ℝ (Fin 4) [⋀^Fin (p + q)]→L[ℝ] ℝ) => s + t)
    (hB (a x) (b x)) (hB (a x) (b' x))))

/-- The wedge of an exact form with a closed form has integral zero. -/
theorem integral_wedgeForms_extDeriv_left (hγ : IsSmoothForm (𝓡 4) γ)
    (hβ : IsSmoothForm (𝓡 4) β) (hd : Manifold.extDeriv (𝓡 4) β = 0) :
    integral (𝓡 4) o (wedgeForms (Manifold.extDeriv (𝓡 4) γ) β) = 0 := by
  have heq : wedgeForms (Manifold.extDeriv (𝓡 4) γ) β =
      Manifold.extDeriv (𝓡 4) (wedgeForms γ β) := by
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    have h := WedgeAlgebra.extDeriv_wedgeForms_apply hγ hβ x v
    have h0 : wedgeForms γ (Manifold.extDeriv (𝓡 4) β) x = 0 := by
      obtain ⟨B, hB⟩ := WedgeAlgebra.exists_continuousBilinear_wedgeAt
        (E := EuclideanSpace ℝ (Fin 4)) (A := ℝ) (p := 1) (q := 2 + 1)
      rw [hd]
      exact (hB (γ x) 0).symm.trans (B (γ x)).map_zero
    rw [h0] at h
    simp at h
    exact h.symm
  rw [heq]
  exact integral_extDeriv_eq_zero o finrank_euclideanSpace_fin.symm
    (WedgeAlgebra.isSmoothForm_wedgeForms hγ hβ)

/-- The wedge of a closed form with an exact form has integral zero. -/
theorem integral_wedgeForms_extDeriv_right (hα : IsSmoothForm (𝓡 4) α)
    (hd : Manifold.extDeriv (𝓡 4) α = 0) (hγ : IsSmoothForm (𝓡 4) γ) :
    integral (𝓡 4) o (wedgeForms α (Manifold.extDeriv (𝓡 4) γ)) = 0 := by
  have heq : wedgeForms α (Manifold.extDeriv (𝓡 4) γ) =
      Manifold.extDeriv (𝓡 4) (wedgeForms α γ) := by
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    have h := WedgeAlgebra.extDeriv_wedgeForms_apply hα hγ x v
    have h0 : wedgeForms (Manifold.extDeriv (𝓡 4) α) γ x = 0 := by
      obtain ⟨B, hB⟩ := WedgeAlgebra.exists_continuousBilinear_wedgeAt
        (E := EuclideanSpace ℝ (Fin 4)) (A := ℝ) (p := 2 + 1) (q := 1)
      rw [hd]
      exact (hB 0 (γ x)).symm.trans (B.map_zero₂ (γ x))
    rw [h0] at h
    simp at h
    exact h.symm
  rw [heq]
  exact integral_extDeriv_eq_zero o finrank_euclideanSpace_fin.symm
    (WedgeAlgebra.isSmoothForm_wedgeForms hα hγ)

/-- **The integral of a wedge of closed forms is unchanged by exact forms.** -/
theorem integral_wedgeForms_congr {α' β' : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    {γ' : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓡 4) α) (hβ : IsSmoothForm (𝓡 4) β)
    (hdα : Manifold.extDeriv (𝓡 4) α = 0) (hdβ : Manifold.extDeriv (𝓡 4) β = 0)
    (hγ : IsSmoothForm (𝓡 4) γ) (hγ' : IsSmoothForm (𝓡 4) γ')
    (h : α' = α + Manifold.extDeriv (𝓡 4) γ) (h' : β' = β + Manifold.extDeriv (𝓡 4) γ') :
    integral (𝓡 4) o (wedgeForms α' β') = integral (𝓡 4) o (wedgeForms α β) := by
  have hg := hγ.extDeriv
  have hg' := hγ'.extDeriv
  have hdg : Manifold.extDeriv (𝓡 4) (Manifold.extDeriv (𝓡 4) γ') = 0 := extDeriv_extDeriv hγ'
  subst h h'
  rw [wedgeForms_add_left, wedgeForms_add_right, wedgeForms_add_right,
    integral_add o (IsSmoothForm.add (WedgeAlgebra.isSmoothForm_wedgeForms hα hβ)
      (WedgeAlgebra.isSmoothForm_wedgeForms hα hg'))
      (IsSmoothForm.add (WedgeAlgebra.isSmoothForm_wedgeForms hg hβ) (WedgeAlgebra.isSmoothForm_wedgeForms hg hg')),
    integral_add o (WedgeAlgebra.isSmoothForm_wedgeForms hα hβ) (WedgeAlgebra.isSmoothForm_wedgeForms hα hg'),
    integral_add o (WedgeAlgebra.isSmoothForm_wedgeForms hg hβ) (WedgeAlgebra.isSmoothForm_wedgeForms hg hg'),
    integral_wedgeForms_extDeriv_right o hα hdα hγ',
    integral_wedgeForms_extDeriv_left o hγ hβ hdβ,
    integral_wedgeForms_extDeriv_left o hγ hg' hdg]
  simp

end FourManifold

end CechDeRham
