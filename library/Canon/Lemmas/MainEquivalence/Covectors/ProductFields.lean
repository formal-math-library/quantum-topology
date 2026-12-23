import Canon.Lemmas.MainEquivalence.Covectors.ProductPoints

/-!
# Powers of coordinate fields of the second factor of a product

The coordinate fields of the second factor of a product of affine schemes act on its functions, and
not on those of the first factor. So do their powers, as differential operators.

## Main results

* `DerivedGeometry.CoordinateSystem.prod_derivOperator_pow`: for products of algebras.
* `DerivedGeometry.ClassicalPrestack.IsProductPoint.derivOperator_pow_apply`: for products of
  points.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry

variable {k : Type u} [Field k]

/-- **Powers of coordinate fields of the second factor** act on its functions. -/
theorem CoordinateSystem.prod_derivOperator_pow {A B C : Type u} [CommRing A] [CommRing B]
    [CommRing C] [Algebra k A] [Algebra k B] [Algebra k C] [Algebra.FormallySmooth k C]
    {φ : A →ₐ[k] B} {ψ : C →ₐ[k] B}
    (h : Function.Bijective (Algebra.TensorProduct.productMap φ ψ)) {i j : ℕ}
    (c : CoordinateSystem k A (Fin i)) (d : CoordinateSystem k C (Fin j)) (l : Fin j) (r : ℕ)
    (a : A) (b : C) :
    ((((prod h c d).reindex finSumFinEquiv).derivOperator (Fin.natAdd i l) ^ r :
      differentialOperators k B) : Module.End k B) (φ a * ψ b) =
        φ a * ψ (((d.derivOperator l ^ r : differentialOperators k C) : Module.End k C) b) := by
  induction r generalizing b with
  | zero => rfl
  | succ r ih =>
    have h₂ : ((prod h c d).reindex finSumFinEquiv).deriv (Fin.natAdd i l) (φ a * ψ b) =
        φ a * ψ (d.deriv l b) := by
      rw [deriv_reindex, finSumFinEquiv_symm_apply_natAdd, Derivation.leibniz,
        prod_deriv_inr_right, prod_deriv_inr_left, smul_zero, add_zero, smul_eq_mul]
    rw [pow_succ, pow_succ]
    exact (congrArg _ h₂).trans (ih _)

/-- **Powers of coordinate fields of the second point** act on its functions. -/
theorem ClassicalPrestack.IsProductPoint.derivOperator_pow_apply {W T : ClassicalPrestack k}
    {w : W.obj} {u : T.obj} {P : (W.prod T).obj} {m : w ⟶ P.fst} {n : u ⟶ P.snd}
    (h : IsProductPoint m n) [Algebra.FormallySmooth k (T.p.obj u)] {i j : ℕ}
    (c : CoordinateSystem k (W.p.obj w) (Fin i)) (d : CoordinateSystem k (T.p.obj u) (Fin j))
    (l : Fin j) (r : ℕ) (a : W.p.obj w) (b : T.p.obj u) :
    (((h.coordinates c d).derivOperator (Fin.natAdd i l) ^ r :
      differentialOperators k ((W.prod T).p.obj P)) : Module.End k ((W.prod T).p.obj P))
        ((W.p.map m).hom a * (T.p.map n ≫ eqToHom P.base_eq).hom b) =
      (W.p.map m).hom a * (T.p.map n ≫ eqToHom P.base_eq).hom
        (((d.derivOperator l ^ r : differentialOperators k (T.p.obj u)) :
          Module.End k (T.p.obj u)) b) :=
  CoordinateSystem.prod_derivOperator_pow h c d l r a b

end DerivedGeometry

end
