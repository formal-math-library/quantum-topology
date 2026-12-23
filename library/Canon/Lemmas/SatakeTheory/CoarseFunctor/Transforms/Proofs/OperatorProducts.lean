import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.FiniteFactors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.OperatorTensor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.TwistedCovectors

/-!
# Products with modules that are finite over the functions

Let a module over the differential operators of a smooth algebra be the product of two others.  If
the second one is finite over the functions, then the covectors are those of the first one.  If the
second one consists of the operators and the product is finite over them, then the first one is
finite over the functions.

## Main results

* `SatakeTheory.IsOperatorProduct.isCharacteristic`: covectors of products.
* `SatakeTheory.IsOperatorProduct.finite`: products with the operators.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry TensorProduct
open SmoothCrystals (functionsModule)

namespace SatakeTheory.IsOperatorProduct

attribute [local instance] functionsModule

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R] {n : ℕ}

section Free

variable {N T : ModuleCat.{u} (differentialOperators k R)}
  {τ : N →+ ModuleCat.of (differentialOperators k R) (differentialOperators k R) →+ T}
  (h : IsOperatorProduct τ)

include h

/-- **A module whose product with the operators is finite** is finite over the functions. -/
theorem finite [CharZero k] [Algebra.Smooth k R] (c : CoordinateSystem k R (Fin n))
    [Module.Finite (differentialOperators k R) T] : Module.Finite R N := by
  let := functionsModule (ModuleCat.of (differentialOperators k R) (differentialOperators k R))
  obtain ⟨e, he⟩ := h.exists_equiv
  exact DifferentialFrame.finite_of_finite_product (Φ := c.differentialFrame) (N := N) (T := T)
    (τ := τ) (e := e) (fun r m => rfl) (fun r P => rfl) (fun r m P => h.map_smul_left r m P)
    (fun i m P => h.leibniz (P := c.differentialFrame.op i)
      (fun a b => (c.deriv i).leibniz a b) m P) he

/-- A module whose product with the operators is zero is zero. -/
theorem subsingleton [Subsingleton T] : Subsingleton N := by
  let := functionsModule (ModuleCat.of (differentialOperators k R) (differentialOperators k R))
  obtain ⟨e, he⟩ := h.exists_equiv
  let ε : differentialOperators k R →ₗ[R] R :=
    { toFun P := (P : Module.End k R) 1
      map_add' P Q := rfl
      map_smul' r P := rfl }
  refine subsingleton_of_forall_eq 0 fun m => ?_
  have h₀ : m ⊗ₜ[R] (1 : differentialOperators k R) = 0 := e.injective (Subsingleton.elim _ _)
  have h₁ : ε 1 = 1 := rfl
  simpa [h₁] using congrArg (TensorProduct.rid R N ∘ LinearMap.lTensor N ε) h₀

end Free

variable [CharZero k] [Algebra.Smooth k R] (c : CoordinateSystem k R (Fin n))
  {M N T : ModuleCat.{u} (differentialOperators k R)} {τ : M →+ N →+ T}

/-- **Covectors of products** with modules that are finite over the functions. -/
theorem isCharacteristic (h : IsOperatorProduct τ) [Module.Finite R N]
    {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A] {α : A →ₐ[k] End M}
    {β : A →ₐ[k] End T} (hα : ∀ a x y, τ ((α a).hom x) y = (β a).hom (τ x y))
    {K : Type*} [CommRing K] [IsDomain K] {q : A ⊗[k] R →+* K} {ζ : Fin n → K}
    (hζ : c.IsCharacteristic β q ζ) : c.IsCharacteristic α q ζ := by
  obtain ⟨m, y, hy⟩ := Module.Finite.exists_fin (R := R) (M := N)
  have hop (i : Fin n) (x : M) (z : N) : c.differentialFrame.op i • τ x z =
      τ (c.differentialFrame.op i • x) z + τ x (c.differentialFrame.op i • z) :=
    h.leibniz (P := c.differentialFrame.op i) (fun a b => (c.deriv i).leibniz a b) x z
  choose a ha using fun i j => (Submodule.mem_span_range_iff_exists_fun R).1
    (hy.ge (Submodule.mem_top (x := c.differentialFrame.op i • y j)))
  let D := differentialOperators k R
  have hspan : Submodule.span D (⋃ j, Set.range fun x => τ x (y j)) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun z => ?_
    obtain ⟨e, he⟩ := h.exists_equiv
    obtain ⟨z, rfl⟩ := e.surjective z
    induction z with
    | zero => rw [map_zero]; exact zero_mem _
    | add z z' hz hz' => rw [map_add]; exact add_mem hz hz'
    | tmul x z =>
      rw [he]
      induction hy.ge (Submodule.mem_top (x := z)) using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨j, rfl⟩ := hz
        exact Submodule.subset_span (Set.mem_iUnion.2 ⟨j, x, rfl⟩)
      | zero => rw [map_zero]; exact zero_mem _
      | add z z' _ _ hz hz' => rw [map_add]; exact add_mem hz hz'
      | smul r z _ hz =>
        rw [h.map_smul_right]
        exact Submodule.smul_mem _ (mulOperator r : D) hz
  have hid : (AlgHom.id k R).toRingHom.Smooth := RingHom.Smooth.id R
  have hc (i l : Fin n) : c.deriv i (c.coord l) = if i = l then 1 else 0 := c.deriv_coord i l
  obtain ⟨η, hη, h'⟩ := CoordinateSystem.IsCharacteristic.of_twist (c := c) (e := c) hid
    (ℓ := fun j => τ.flip (y j)) hspan (fun j a x => hα a x (y j))
    (fun j a x => h.map_smul_left a x (y j))
    (t := fun i j j' => DistribSMul.toAddMonoidHom T (mulOperator (a i j j') : D))
    (fun i j j' => AddSubgroup.subset_closure ⟨1, a i j j', fun y => by
      rw [map_one]
      rfl⟩)
    (fun i j x => by
      refine (hop i x (y j)).trans (congrArg₂ (· + ·) ?_ ?_)
      · rw [Finset.sum_eq_single i (fun l _ hl => by simp [hc, hl.symm]) (by simp)]
        simp [hc]
      · rw [← ha i j, map_sum]
        exact Finset.sum_congr rfl fun j' _ => h.map_smul_right _ _ _) hζ
  obtain rfl : ζ = η := funext fun i => by
    rw [hη, Finset.sum_eq_single i (fun l _ hl => by simp [hc, hl.symm]) (by simp)]
    simp [hc, ← Algebra.TensorProduct.one_def]
  have hq : (Algebra.TensorProduct.map (AlgHom.id k A) (AlgHom.id k R)) = AlgHom.id k _ :=
    Algebra.TensorProduct.map_id
  rw [hq] at h'
  exact h'

end SatakeTheory.IsOperatorProduct

end
