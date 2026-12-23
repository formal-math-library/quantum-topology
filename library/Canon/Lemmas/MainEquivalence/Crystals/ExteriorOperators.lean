import Canon.Lemmas.ClassicalLanglands.LocalFrame.Frame
import Canon.Lemmas.MainEquivalence.Covectors.ProductCoordinates

/-!
# Differential operators of a tensor product

The differential operators of a tensor product of algebras with coordinates are sums of products of
operators of the factors.  So the exterior product of the operators of the factors, as modules over
themselves, is free of rank one.

## Main results

* `DerivedGeometry.CoordinateSystem.eq_top_of_mem`: functions and coordinate fields generate the
  operators.
* `DerivedGeometry.bijective_smul_exterior`: exterior products of the operators are free.
-/

noncomputable section

open TensorProduct

namespace DerivedGeometry

variable {k A C B : Type*} [Field k] [CharZero k] [CommRing A] [CommRing C] [CommRing B]
  [Algebra k A] [Algebra k C] [Algebra k B] {n m : ℕ}

/-- **Functions and coordinate fields generate the differential operators.** -/
theorem CoordinateSystem.eq_top_of_mem (c : CoordinateSystem k A (Fin n))
    {S : Subring (differentialOperators k A)} (h : ∀ a, mulOperator a ∈ S)
    (h' : ∀ l, c.derivOperator l ∈ S) : S = ⊤ := by
  refine (Subring.eq_top_iff' S).2 fun L => ?_
  obtain ⟨p, rfl⟩ := c.differentialFrame.normalForm_bijective.2 L
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [DifferentialFrame.normalFormHom]
    erw [AddMonoidAlgebra.liftNC_single]
    refine S.mul_mem (h a) ?_
    induction m using Finsupp.induction with
    | zero =>
      rw [ofAdd_zero, map_one]
      exact S.one_mem
    | single_add i e f _ _ ih =>
      rw [ofAdd_add, map_mul, DifferentialFrame.monomialHom_single]
      exact S.mul_mem (S.pow_mem (h' i) e) ih
  | add p q hp hq =>
    rw [map_add]
    exact S.add_mem hp hq

variable {i : A →ₐ[k] B} {j : C →ₐ[k] B}

/-- The operators that act on products of functions by operators of the factors. -/
def factorOperators (i : A →ₐ[k] B) (j : C →ₐ[k] B) : Submonoid (differentialOperators k B) where
  carrier := {L | ∃ (P : differentialOperators k A) (Q : differentialOperators k C), ∀ r s,
    (L : Module.End k B) (i r * j s) = i ((P : Module.End k A) r) * j ((Q : Module.End k C) s)}
  one_mem' := ⟨1, 1, fun _ _ => rfl⟩
  mul_mem' := by
    rintro L L' ⟨P, Q, h⟩ ⟨P', Q', h'⟩
    exact ⟨P * P', Q * Q', fun r s => (congrArg (L : Module.End k B) (h' r s)).trans (h _ _)⟩

variable (h : Function.Bijective (Algebra.TensorProduct.productMap i j))
  (c : CoordinateSystem k A (Fin n)) (d : CoordinateSystem k C (Fin m))
  [Algebra.FormallySmooth k C]

include h c d

/-- **The operators of a tensor product** are sums of products of operators of the factors. -/
theorem mem_closure_factorOperators (L : differentialOperators k B) :
    L ∈ AddSubgroup.closure (factorOperators i j : Set (differentialOperators k B)) := by
  have h₁ : Subring.closure (factorOperators i j : Set (differentialOperators k B)) = ⊤ := by
    refine ((CoordinateSystem.prod h c d).reindex finSumFinEquiv).eq_top_of_mem (fun b => ?_)
      fun l => Subring.subset_closure ?_
    · obtain ⟨t, rfl⟩ := h.2 b
      induction t with
      | zero =>
        rw [map_zero, map_zero]
        exact Subring.zero_mem _
      | add x y hx hy =>
        rw [map_add, map_add]
        exact Subring.add_mem _ hx hy
      | tmul a c =>
        refine Subring.subset_closure ⟨mulOperator a, mulOperator c, fun r s => ?_⟩
        simp
        ring
    · obtain ⟨l, rfl⟩ := finSumFinEquiv.surjective l
      rcases l with l | l
      · refine ⟨c.derivOperator l, 1, fun r s => ?_⟩
        change ((CoordinateSystem.prod h c d).reindex finSumFinEquiv).deriv _ (i r * j s) =
          i (c.deriv l r) * j s
        simp [CoordinateSystem.deriv_reindex, mul_comm]
      · refine ⟨1, d.derivOperator l, fun r s => ?_⟩
        change ((CoordinateSystem.prod h c d).reindex finSumFinEquiv).deriv _ (i r * j s) =
          i r * j (d.deriv l s)
        simp [CoordinateSystem.deriv_reindex]
  have h₂ : L ∈ Subring.closure (factorOperators i j : Set (differentialOperators k B)) :=
    h₁ ▸ Subring.mem_top L
  rwa [Subring.mem_closure_iff, Submonoid.closure_eq] at h₂

/-- Operators of the factors have a product. -/
theorem exists_factorOperator (P : differentialOperators k A) (Q : differentialOperators k C) :
    ∃ L : differentialOperators k B, ∀ r s, (L : Module.End k B) (i r * j s) =
      i ((P : Module.End k A) r) * j ((Q : Module.End k C) s) := by
  let b := (CoordinateSystem.prod h c d).reindex finSumFinEquiv
  let S : Subring (differentialOperators k A) :=
    { carrier := {P | ∃ L : differentialOperators k B, ∀ r s, (L : Module.End k B) (i r * j s) =
        i ((P : Module.End k A) r) * j s}
      one_mem' := ⟨1, fun _ _ => rfl⟩
      zero_mem' := ⟨0, fun _ _ => by simp⟩
      mul_mem' := by
        rintro P P' ⟨L, h⟩ ⟨L', h'⟩
        exact ⟨L * L', fun r s => (congrArg (L : Module.End k B) (h' r s)).trans (h _ _)⟩
      add_mem' := by
        rintro P P' ⟨L, h⟩ ⟨L', h'⟩
        exact ⟨L + L', fun r s => (congrArg₂ (· + ·) (h r s) (h' r s)).trans (by simp [add_mul])⟩
      neg_mem' := by
        rintro P ⟨L, h⟩
        exact ⟨-L, fun r s => (congrArg Neg.neg (h r s)).trans (by simp)⟩ }
  let S' : Subring (differentialOperators k C) :=
    { carrier := {Q | ∃ L : differentialOperators k B, ∀ r s, (L : Module.End k B) (i r * j s) =
        i r * j ((Q : Module.End k C) s)}
      one_mem' := ⟨1, fun _ _ => rfl⟩
      zero_mem' := ⟨0, fun _ _ => by simp⟩
      mul_mem' := by
        rintro P P' ⟨L, h⟩ ⟨L', h'⟩
        exact ⟨L * L', fun r s => (congrArg (L : Module.End k B) (h' r s)).trans (h _ _)⟩
      add_mem' := by
        rintro P P' ⟨L, h⟩ ⟨L', h'⟩
        exact ⟨L + L', fun r s => (congrArg₂ (· + ·) (h r s) (h' r s)).trans (by simp [mul_add])⟩
      neg_mem' := by
        rintro P ⟨L, h⟩
        exact ⟨-L, fun r s => (congrArg Neg.neg (h r s)).trans (by simp)⟩ }
  have h₁ : P ∈ S := (c.eq_top_of_mem (S := S) (fun a => ⟨mulOperator (i a), fun r s => by
    simp [mul_assoc]⟩) fun l => ⟨b.derivOperator (finSumFinEquiv (.inl l)), fun r s => by
      change b.deriv _ (i r * j s) = i (c.deriv l r) * j s
      simp [b, CoordinateSystem.deriv_reindex, mul_comm]⟩) ▸ Subring.mem_top P
  have h₂ : Q ∈ S' := (d.eq_top_of_mem (S := S') (fun a => ⟨mulOperator (j a), fun r s => by
    simp [mul_left_comm]⟩) fun l => ⟨b.derivOperator (finSumFinEquiv (.inr l)), fun r s => by
      change b.deriv _ (i r * j s) = i r * j (d.deriv l s)
      simp [b, CoordinateSystem.deriv_reindex]⟩) ▸ Subring.mem_top Q
  obtain ⟨L, hL⟩ := h₁
  obtain ⟨L', hL'⟩ := h₂
  exact ⟨L * L', fun r s => (congrArg (L : Module.End k B) (hL' r s)).trans (hL _ _)⟩

/-- **The exterior product of the operators is free of rank one**, on the product of the units. -/
theorem bijective_smul_exterior {T : Type*} [AddCommGroup T] [Module (differentialOperators k B) T]
    (e : differentialOperators k A ⊗[k] differentialOperators k C ≃+ T)
    (he : ∀ (P : differentialOperators k A) (Q : differentialOperators k C)
      (L : differentialOperators k B), (∀ r s, (L : Module.End k B) (i r * j s) =
        i ((P : Module.End k A) r) * j ((Q : Module.End k C) s)) →
          ∀ x y, L • e (x ⊗ₜ y) = e ((P * x) ⊗ₜ (Q * y))) :
    Function.Bijective fun L : differentialOperators k B => L • e (1 ⊗ₜ 1) := by
  constructor
  · -- an operator is determined by its values on products of functions
    let v (r : A) (s : C) : differentialOperators k A ⊗[k] differentialOperators k C →ₗ[k] B :=
      LinearMap.mul' k B ∘ₗ TensorProduct.map
        (i.toLinearMap ∘ₗ LinearMap.applyₗ r ∘ₗ (differentialOperators k A).val.toLinearMap)
        (j.toLinearMap ∘ₗ LinearMap.applyₗ s ∘ₗ (differentialOperators k C).val.toLinearMap)
    let w (r : A) (s : C) : T →+ B := (v r s).toAddMonoidHom.comp e.symm.toAddMonoidHom
    have hw (L : differentialOperators k B) (r : A) (s : C) :
        w r s (L • e (1 ⊗ₜ 1)) = (L : Module.End k B) (i r * j s) := by
      induction mem_closure_factorOperators h c d L using AddSubgroup.closure_induction with
      | mem L hL =>
        obtain ⟨P, Q, hL⟩ := hL
        rw [he P Q L hL, mul_one, mul_one, hL]
        exact congrArg (v r s) (e.symm_apply_apply (P ⊗ₜ Q))
      | zero => rw [zero_smul, map_zero, ZeroMemClass.coe_zero, LinearMap.zero_apply]
      | add L L' _ _ hL hL' =>
        rw [add_smul, map_add, hL, hL']
        rfl
      | neg L _ hL =>
        rw [neg_smul, map_neg, hL]
        rfl
    intro L L' hL
    refine Subtype.ext (LinearMap.ext fun b => ?_)
    obtain ⟨t, rfl⟩ := h.2 b
    induction t with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul r s =>
      rw [Algebra.TensorProduct.productMap_apply_tmul, ← hw, ← hw]
      exact congrArg (w r s) hL
  · intro x
    obtain ⟨x, rfl⟩ := e.surjective x
    induction x with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨L, hL⟩ := hx
      obtain ⟨L', hL'⟩ := hy
      exact ⟨L + L', (add_smul L L' _).trans
        ((congrArg₂ (· + ·) hL hL').trans (map_add e x y).symm)⟩
    | tmul P Q =>
      obtain ⟨L, hL⟩ := exists_factorOperator h c d P Q
      exact ⟨L, (he P Q L hL 1 1).trans (by rw [mul_one, mul_one])⟩

end DerivedGeometry

end
