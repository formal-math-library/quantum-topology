import Canon.Lemmas.Soergel.RouquierModel
import Canon.Published3.Soergel.HochschildHomologyMap

/-!
# The Hochschild homology of a sum of two bimodules

Some proofs split the graded bimodule underlying a complex into two summands by
`Soergel.BimoduleComplex.GrSum` and its Hochschild homology into the homologies of the summands.
The splitting is an official sum of shifted bimodules, with two summands, and the isomorphism of the
Hochschild homologies is the inverse of the official one.

## Main results

* `Published3.Links.HochschildSum.isShiftedSum`: the splitting.
* `Published3.Links.HochschildSum.hochschildHomologyEquiv_apply`: the isomorphism.
-/

noncomputable section

open Soergel BimoduleComplex

namespace Published3.Links.HochschildSum

variable {k : Type} [CommRing k] {n : ℕ} {X A B : BimoduleComplex k n} {a b a' b' : ℤ}
  (S : GrSum X A B a b a' b')

/-- The inclusions of the two summands. -/
def incl : ∀ r : Fin 2, (![A, B] r).carrier →ₗ[k] X.carrier
  | 0 => S.e.symm.toLinearMap ∘ₗ LinearMap.inl k A.carrier B.carrier
  | 1 => S.e.symm.toLinearMap ∘ₗ LinearMap.inr k A.carrier B.carrier

/-- The sum of the inclusions of two elements. -/
theorem sum_incl (x : ∀ r : Fin 2, (![A, B] r).carrier) :
    ∑ r, incl S r (x r) = S.e.symm (x 0, x 1) := by
  rw [Fin.sum_univ_two]
  exact (map_add S.e.symm _ _).symm.trans
    (congrArg S.e.symm (Prod.ext (add_zero (x 0)) (zero_add (x 1))))

/-- A splitting into two summands is officially a sum of shifted bimodules. -/
theorem isShiftedSum : IsShiftedSum X ![A, B] ![-a, -a'] ![-b, -b'] (incl S) where
  isBimodHom r := by
    match r with
    | 0 =>
      refine ⟨fun i x => S.symm_xl_inl i x, fun i x => S.symm_xr_inl i x, fun p q x hx => ?_⟩
      change S.e.symm (x, 0) ∈ X.piece (p + -a) (q + -b)
      rw [S.mem, S.e.apply_symm_apply, neg_add_cancel_right, neg_add_cancel_right]
      exact ⟨hx, zero_mem _⟩
    | 1 =>
      refine ⟨fun i x => S.symm_xl_inr i x, fun i x => S.symm_xr_inr i x, fun p q x hx => ?_⟩
      change S.e.symm (0, x) ∈ X.piece (p + -a') (q + -b')
      rw [S.mem, S.e.apply_symm_apply, neg_add_cancel_right, neg_add_cancel_right]
      exact ⟨zero_mem _, hx⟩
  bijective := by
    simp only [sum_incl]
    refine S.e.symm.bijective.comp ⟨fun x y hxy => funext fun r => ?_, fun z => ⟨fun
      | 0 => z.1
      | 1 => z.2, rfl⟩⟩
    match r with
    | 0 => exact congrArg Prod.fst hxy
    | 1 => exact congrArg Prod.snd hxy

/-- **The isomorphism of the Hochschild homologies** in the proofs undoes the official one: it gives
back the two classes, whose degrees are written in another way. -/
theorem hochschildHomologyEquiv_apply (i p q : ℤ)
    (x : ∀ r, hochschildHomology (![A, B] r) i (p - ![-a, -a'] r) (q - ![-b, -b'] r)) :
    S.hochschildHomologyEquiv i p q ((isShiftedSum S).hochschildHomologyEquiv i p q x) =
      (hochschildHomologyMap (IsBimodHom.id A) i (p - -a) (q - -b) (p + a) (q + b) (by simp)
        (by simp) (x 0), hochschildHomologyMap (IsBimodHom.id B) i (p - -a') (q - -b') (p + a')
          (q + b') (by simp) (by simp) (x 1)) := by
  choose c hc using fun r => hochschildHomology.mk_surjective (![A, B] r) i (p - ![-a, -a'] r)
    (q - ![-b, -b'] r) (x r)
  obtain rfl : (fun r => hochschildHomology.mk _ i _ _ (c r)) = x := funext hc
  let d (r : Fin 2) : ↥(X.hochschildCycles i p q) :=
    ⟨(incl S r).compLeft (Finset (Fin n)) (c r), compLeft_mem_hochschildCycles
      ((isShiftedSum S).isBimodHom r) (by simp) (by simp) (c r) (c r).2⟩
  have h : (isShiftedSum S).hochschildHomologyEquiv i p q (fun r =>
      hochschildHomology.mk _ i _ _ (c r)) = hochschildHomology.mk X i p q (∑ r, d r) := by
    rw [map_sum]
    simp only [IsShiftedSum.hochschildHomologyEquiv, LinearEquiv.ofBijective_apply,
      LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.proj_apply, hochschildHomologyMap_mk, d]
  have hJ (J : Finset (Fin n)) : S.e ((∑ r, d r).1 J) = ((c 0).1 J, (c 1).1 J) := by
    rw [Submodule.coe_sum, Finset.sum_apply]
    exact (congrArg S.e (sum_incl S fun r => (c r).1 J)).trans (S.e.apply_symm_apply _)
  rw [h]
  exact Prod.ext
    (congrArg (hochschildHomology.mk A i _ _)
      (Subtype.ext (funext fun J => congrArg Prod.fst (hJ J))))
    (congrArg (hochschildHomology.mk B i _ _)
      (Subtype.ext (funext fun J => congrArg Prod.snd (hJ J))))

end Published3.Links.HochschildSum
