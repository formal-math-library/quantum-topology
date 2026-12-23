import Canon.Lemmas.Manifold.Dolbeault.Ring
import Canon.Lemmas.FurtherTheorems.HyperkahlerWeights.TorusForms

/-!
# The product of two classes of degree one on a complex torus

On the complex torus of dimension two the forms `dz̄₁` and `dz̄₂` have Dolbeault classes, and the
class of their product `dz̄₁ ∧ dz̄₂` is not zero, since the mean of a form `∂̄ζ` is zero.

* `Manifold.TorusProduct.dzbar i`: the form `dz̄ᵢ`.
* `Manifold.TorusProduct.exists_isWedgeProduct_ne_zero`: the classes and their product.
-/

open scoped Manifold ContDiff ComplexConjugate
open Complex (I)
open RozanskyWitten FurtherTheorems.HyperkahlerWeights
open Manifold.DolbeaultCohomology (IsClassOf IsWedgeProduct)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.TorusProduct

/-- A constant one-form on the torus is smooth. -/
theorem isSmoothForm_const (c : Coord 2 [⋀^Fin 1]→L[ℝ] ℂ) :
    IsSmoothForm 𝓘(ℝ, Coord 2) fun x : TwoTorus =>
      (show TangentSpace 𝓘(ℝ, Coord 2) x [⋀^Fin 1]→L[ℝ] ℂ from c) := fun x =>
  (contDiffOn_const (c := c)).congr fun _ hz => TorusForms.form_eqOn (fun _ => c) x hz

/-- A constant one-form on the torus is closed. -/
theorem extDeriv_const (c : Coord 2 [⋀^Fin 1]→L[ℝ] ℂ) (x : TwoTorus) (v : Fin 2 → Coord 2) :
    (show Coord 2 [⋀^Fin 2]→L[ℝ] ℂ from extDeriv 𝓘(ℝ, Coord 2) (fun x : TwoTorus =>
      (show TangentSpace 𝓘(ℝ, Coord 2) x [⋀^Fin 1]→L[ℝ] ℂ from c)) x) v = 0 := by
  obtain ⟨z, rfl⟩ := TorusForms.isQuotientMap_proj.surjective x
  have hv : v = ![v 0, v 1] := funext fun i => by fin_cases i <;> rfl
  rw [hv]
  refine (TorusForms.extDeriv_apply (fun _ => c) z (v 0) (v 1)).trans ?_
  have h : TorusForms.onPlane (fun _ => c) = fun _ => c := rfl
  rw [h]
  simp

/-- A constant one-form on the torus is killed by `∂̄`. -/
theorem dolbeault_const (c : Coord 2 [⋀^Fin 1]→L[ℝ] ℂ) :
    dolbeault (fun x : TwoTorus =>
      (show TangentSpace 𝓘(ℝ, Coord 2) x [⋀^Fin 1]→L[ℝ] ℂ from c)) = 0 := by
  funext x
  refine ContinuousAlternatingMap.ext (M := Coord 2) fun v => ?_
  have h1 := extDeriv_const c x v
  have h2 := extDeriv_const (c.compContinuousLinearMap
    (((-I) • ContinuousLinearMap.id ℂ (Coord 2)).restrictScalars ℝ)) x fun l => I • v l
  exact (congrArg₂ (fun a b : ℂ => (2 : ℂ)⁻¹ * (a + I * b)) h1 h2).trans
    (by rw [mul_zero, add_zero, mul_zero]; rfl)

/-- The form `dz̄ᵢ` on the torus. -/
def dzbar (i : Fin 2) : (x : TwoTorus) → TangentSpace 𝓘(ℝ, Coord 2) x [⋀^Fin 1]→L[ℝ] ℂ := fun _ =>
  show Coord 2 [⋀^Fin 1]→L[ℝ] ℂ from
    ContinuousAlternatingMap.ofSubsingleton ℝ (Coord 2) ℂ (0 : Fin 1) (SemiFlat.conjCoord i)

/-- The form `dz̄ᵢ` is smooth and of type `(0, 1)`. -/
theorem dzbar_mem (i : Fin 2) : dzbar i ∈ antilinearForms (Coord 2) TwoTorus 1 := by
  refine ⟨isSmoothForm_const _, fun x v j => ?_⟩
  obtain rfl : j = 0 := Fin.fin_one_eq_zero j
  change SemiFlat.conjCoord i (Function.update v 0 (I • v 0) 0) = -(I * SemiFlat.conjCoord i (v 0))
  simp [SemiFlat.conjCoord]

/-- The value of the product of two constant one-forms. -/
theorem wedgeAt_apply (a b : Coord 2 →L[ℝ] ℂ) (u v : Coord 2) :
    wedgeAt (ContinuousAlternatingMap.ofSubsingleton ℝ (Coord 2) ℂ (0 : Fin 1) a)
      (ContinuousAlternatingMap.ofSubsingleton ℝ (Coord 2) ℂ (0 : Fin 1) b) ![u, v] =
      a u * b v - a v * b u := by
  simp only [wedgeAt, ContinuousAlternatingMap.smul_apply,
    ContinuousMultilinearMap.alternatization_apply_apply]
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin (1 + 1)))) = {1, Equiv.swap 0 1} := by decide
  rw [hu, Finset.sum_pair (by decide)]
  simp [finSumFinEquiv, sub_eq_add_neg]

/-- The classes of `dz̄₁` and `dz̄₂` on the complex torus of dimension two: the class of
`dz̄₁ ∧ dz̄₂` is their product, and it is not zero. -/
theorem exists_isWedgeProduct_ne_zero :
    ∃ (a b : DolbeaultCohomology (Coord 2) TwoTorus 1) (c : DolbeaultCohomology (Coord 2) TwoTorus 2),
      IsClassOf (dzbar 0) a ∧ IsClassOf (dzbar 1) b ∧ IsClassOf (wedgeForms (dzbar 0) (dzbar 1)) c ∧
        IsWedgeProduct a b c ∧ c ≠ 0 := by
  obtain ⟨a, ha⟩ := DolbeaultCohomology.exists_class (dzbar_mem 0) (dolbeault_const _)
  obtain ⟨b, hb⟩ := DolbeaultCohomology.exists_class (dzbar_mem 1) (dolbeault_const _)
  obtain ⟨c, hc⟩ := DolbeaultCohomology.exists_isWedgeProduct a b (rfl : 1 + 1 = 2)
  have hc' : IsClassOf (wedgeForms (dzbar 0) (dzbar 1)) c := hc.choose_spec _ _ ha hb
  refine ⟨a, b, c, ha, hb, hc', hc, ?_⟩
  rintro rfl
  obtain ⟨h, h', hmk⟩ := hc'
  obtain ⟨⟨ζ, hζ⟩, he⟩ := (Submodule.Quotient.mk_eq_zero _).1 hmk
  have h0 := TorusForms.eq_zero_of_dolbeault_eq hζ
    (η := wedgeAt (ContinuousAlternatingMap.ofSubsingleton ℝ (Coord 2) ℂ (0 : Fin 1)
        (SemiFlat.conjCoord 0))
      (ContinuousAlternatingMap.ofSubsingleton ℝ (Coord 2) ℂ (0 : Fin 1) (SemiFlat.conjCoord 1))) he
  have h1 := wedgeAt_apply (SemiFlat.conjCoord 0) (SemiFlat.conjCoord 1)
    (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  rw [h0] at h1
  simp [SemiFlat.conjCoord] at h1

end Manifold.TorusProduct
