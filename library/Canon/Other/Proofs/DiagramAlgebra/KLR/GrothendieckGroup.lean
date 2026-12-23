import Canon.Other.Proofs.Category.GradedProjective.Dual
import Canon.Other.Proofs.Category.GradedProjective.Tensor
import Canon.Other.Proofs.DiagramAlgebra.KLR.Projective
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Induction, restriction and duality on the Grothendieck group of KLR algebras

Induction along juxtaposition multiplies `K₀(R)`. The restriction of a projective
`R(ν + ν')`-module `P` to `R(ν) ⊗ R(ν')` is `1_{ν,ν'} P`. Its classes make `K₀(R)` a coalgebra,
and the duality `P ↦ HOM(P, R(ν))^ψ` gives the bar involution.

## Main definitions

* `Canon.KLR.indProduct P`: the product given by induction.
* `Canon.KLR.IsRestriction M N`: `N` is the restriction `1_{ν,ν'} M`.
* `Canon.KLR.IsRestrictionCoproduct P Δ`: `Δ` is the comultiplication `[Res]`.
* `Canon.KLR.bar P`: the bar involution.
-/

noncomputable section

namespace Canon

open Matrix MulOpposite TensorProduct

namespace KLR

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] {P : KLRParameters D k}
  {ν ν' : I →₀ ℕ}

/-- The grading of `R(ν) ⊗ R(ν')`. -/
abbrev tensorDegreePiece (P : KLRParameters D k) (ν ν' : I →₀ ℕ) :
    ℤ → Submodule k (KLRAlgebra P ν ⊗[k] KLRAlgebra P ν') :=
  tensorPiece (degreePiece P ν) (degreePiece P ν')

/-- The part `1_{ν,ν'} M` of a projective `R(ν + ν')`-module that the unit of `R(ν) ⊗ R(ν')`
cuts out. -/
def restrictionModule (M : Proj P (ν + ν')) : Submodule k (M.index → KLRAlgebra P (ν + ν')) :=
  M.rowModule.restrictScalars k ⊓
    LinearMap.eqLocus (LinearMap.compLeft (LinearMap.mulLeft k (concatUnit P ν ν')) M.index)
      LinearMap.id

/-- `N` is the restriction `Res_{ν,ν'} M = 1_{ν,ν'} M` of `M`: a bijection of `1_{ν,ν'} M` with
the module of `N` that preserves degrees and turns the action of juxtapositions into the action
of `R(ν) ⊗ R(ν')`. It is stated for finitely generated graded projectives, on objects up to
isomorphism, as `[Res]` on `K₀(R)` needs.


-/
def IsRestriction (M : Proj P (ν + ν')) (N : GradedProjective (tensorDegreePiece P ν ν')) :
    Prop :=
  ∃ f : restrictionModule M ≃ₗ[k] N.rowModule.restrictScalars k,
    (∀ (v : restrictionModule M) (n : ℤ), v.1 ∈ M.rowPiece n ↔ (f v).1 ∈ N.rowPiece n) ∧
      ∀ (c : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν') (v w : restrictionModule M),
        w.1 = juxtapose P ν ν' c • v.1 → (f w).1 = c • (f v).1

variable (P)

open scoped Classical in
/-- The product of `K₀(R)` given by induction: `[M] * [N] = [Ind_{ν,ν'} (M ⊗ N)]`.


-/
def indProduct : K0 P →ₗ[LaurentPolynomial ℤ] K0 P →ₗ[LaurentPolynomial ℤ] K0 P :=
  DirectSum.toModule _ _ _ fun ν =>
    LinearMap.flip <| DirectSum.toModule _ _ _ fun ν' =>
      ((GradedProjective.K0.pair (juxtapose P ν ν') (juxtapose_mem_degreePiece P ν ν')).compr₂
        (DirectSum.lof (LaurentPolynomial ℤ) (I →₀ ℕ)
          (fun μ => GradedProjective.K0 (degreePiece P μ)) (ν + ν'))).flip

@[simp] lemma indProduct_of {ν ν' : I →₀ ℕ} (M : Proj P ν) (N : Proj P ν') :
    indProduct P (K0.of P M) (K0.of P N) = K0.of P (indObj P M N) := by
  simp [indProduct, K0.of, indObj]

open scoped Classical in
/-- The component of weight `(ν, ν')` of `K₀(R) ⊗ K₀(R)`, in `K₀(R(ν) ⊗ R(ν'))`. -/
def tensorComponent (ν ν' : I →₀ ℕ) :
    TensorProduct (LaurentPolynomial ℤ) (K0 P) (K0 P) →ₗ[LaurentPolynomial ℤ]
      GradedProjective.K0 (tensorDegreePiece P ν ν') :=
  GradedProjective.K0.tensorHom (degreePiece P ν) (degreePiece P ν') ∘ₗ
    TensorProduct.map (DirectSum.component (LaurentPolynomial ℤ) _ _ ν)
      (DirectSum.component (LaurentPolynomial ℤ) _ _ ν')

/-- `Δ` is the comultiplication `[Res]` of `K₀(R)` over a field: the outer tensor product
identifies `K₀(R(ν)) ⊗ K₀(R(ν'))` with `K₀(R(ν) ⊗ R(ν'))`, and under this identification the
component of weight `(ν, ν')` of `Δ [M]` is the class of `Res_{ν,ν'} M` when `M` has weight
`ν + ν'`, and is `0` otherwise.


-/
def IsRestrictionCoproduct {k : Type v} [Field k] (P : KLRParameters D k)
    (Δ : K0 P →ₗ[LaurentPolynomial ℤ] TensorProduct (LaurentPolynomial ℤ) (K0 P) (K0 P)) : Prop :=
  (∀ ν ν' : I →₀ ℕ, Function.Bijective
      (GradedProjective.K0.tensorHom (degreePiece P ν) (degreePiece P ν'))) ∧
    (∀ (ν ν' : I →₀ ℕ) (M : Proj P (ν + ν')), ∃ N, IsRestriction M N ∧
      tensorComponent P ν ν' (Δ (K0.of P M)) = GradedProjective.K0.of N) ∧
    ∀ (μ ν ν' : I →₀ ℕ) (M : Proj P μ), ν + ν' ≠ μ →
      tensorComponent P ν ν' (Δ (K0.of P M)) = 0

lemma reflection_mem_degreePiece ⦃n : ℤ⦄ ⦃a : KLRAlgebra P ν⦄ (ha : a ∈ degreePiece P ν n) :
    (reflection P ν a).unop ∈ degreePiece P ν n := by
  let W : ℤ → Submodule k (KLRAlgebra P ν)ᵐᵒᵖ := fun j =>
    (degreePiece P ν j).comap (MulOpposite.opLinearEquiv k).symm.toLinearMap
  refine map_mem_of_generators P W
    (fun i j y z hy hz => show z.unop * y.unop ∈ degreePiece P ν (i + j) by
      rw [add_comm i j]; exact SetLike.GradedMul.mul_mem hz hy)
    (reflection P ν).toNonUnitalAlgHom ?_ (fun s => ?_) (fun a s => ?_) (fun a s => ?_) ha
  · show (reflection P ν 1).unop ∈ degreePiece P ν _
    simpa using SetLike.GradedOne.one_mem (A := degreePiece P ν)
  · show (reflection P ν (e P s)).unop ∈ degreePiece P ν _
    simpa using e_mem_degreePiece P s
  · show (reflection P ν (x P ν a * e P s)).unop ∈ degreePiece P ν _
    simpa [← x_mul_e] using x_mul_e_mem_degreePiece P a s
  · show (reflection P ν (tau P ν a * e P s)).unop ∈ degreePiece P ν _
    have h := tau_mul_e_mem_degreePiece P a (s.swap a)
    rw [crossingDegree_swap_self] at h
    simpa [e_mul_tau] using h

open scoped Classical in
/-- The bar involution of `K₀(R)`, induced by the duality `P ↦ HOM(P, R(ν))^ψ`: it is antilinear
and sends a module presented by shifts `a` and idempotent `E` to the one with shifts `-a` and
idempotent `ψ(Eᵀ)`.

-/
def bar : K0 P →+ K0 P :=
  DirectSum.map fun ν =>
    GradedProjective.K0.dual (reflection P ν) (reflection_mem_degreePiece P (ν := ν))

open scoped Classical in
@[simp] lemma bar_of (M : Proj P ν) :
    bar P (K0.of P M) =
      K0.of P (GradedProjective.dualObj (reflection P ν) (reflection_mem_degreePiece P) M) := by
  simp [bar, K0.of, DirectSum.lof_eq_of]

end KLR

end Canon
