import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.ClosedBraid.Trace

/-!
# Functions of positive words that vanish on split closed braids

A function of positive braid words that has the relations of the Hecke algebras, is kept by
rotation and by stabilisation, and is zero when a strand is added is zero if it is zero on the
word of one strand. This is the uniqueness of the Conway normalisation of the Ocneanu trace,
whose parameter is not invertible.
-/

noncomputable section

namespace Canon.BraidWord

open HeckeAlgebra (mk T ofLE)

variable {K : Type*} [Field K] {z : K} (D : (m : ℕ) → List (Fin (m + 1 - 1)) → K)

/-- The linear extension of a function of positive words to the free algebra. -/
def wordFunctional (m : ℕ) : FreeAlgebra K (Fin (m + 1 - 1)) →ₗ[K] K :=
  (FreeAlgebra.basisFreeMonoid K _).constr K fun l => D m l.toList

/-- The linear extension takes the given values on monomials. -/
theorem wordFunctional_monomial (m : ℕ) (l : List (Fin (m + 1 - 1))) :
    wordFunctional D m (monomial l) = D m l := by
  rw [← FreeMonoid.toList_ofList l, ← basisFreeMonoid_eq, wordFunctional, Module.Basis.constr_basis]

variable (hrot : ∀ m u w, D m (u ++ w) = D m (w ++ u))
  (hquad : ∀ m i l, D m (i :: i :: l) = z * D m (i :: l) + D m l)
  (hcomm : ∀ m (i j : Fin (m + 1 - 1)) l, (i : ℕ) + 1 < j →
    D m (i :: j :: l) = D m (j :: i :: l))
  (hbraid : ∀ m (i j : Fin (m + 1 - 1)) l, (i : ℕ) + 1 = j →
    D m (i :: j :: i :: l) = D m (j :: i :: j :: l))

include hrot in
/-- The linear extension is symmetric. -/
theorem wordFunctional_mul_comm (m : ℕ) (x y : FreeAlgebra K (Fin (m + 1 - 1))) :
    wordFunctional D m (x * y) = wordFunctional D m (y * x) :=
  linearMap_ext_monomial (f := (wordFunctional D m).comp (LinearMap.mulRight K y))
    (f' := (wordFunctional D m).comp (LinearMap.mulLeft K y)) (fun u =>
      linearMap_ext_monomial (f := (wordFunctional D m).comp (LinearMap.mulLeft K (monomial u)))
        (f' := (wordFunctional D m).comp (LinearMap.mulRight K (monomial u))) (fun w => by
          simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
            LinearMap.mulRight_apply, ← monomial_append, wordFunctional_monomial]
          exact hrot m u w) y) x

include hquad hcomm hbraid in
/-- The linear extension respects the relations of the Hecke algebra. -/
theorem wordFunctional_rel (m : ℕ) {x x' : FreeAlgebra K (Fin (m + 1 - 1))}
    (h : HeckeAlgebra.Rel z 1 (m + 1) x x') (y : FreeAlgebra K (Fin (m + 1 - 1))) :
    wordFunctional D m (x * y) = wordFunctional D m (x' * y) := by
  refine linearMap_ext_monomial (f := (wordFunctional D m).comp (LinearMap.mulLeft K x))
    (f' := (wordFunctional D m).comp (LinearMap.mulLeft K x')) (fun l => ?_) y
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply]
  have e₁ : ∀ i, FreeAlgebra.ι K i * monomial l = monomial (i :: l) := fun i => by
    simp [monomial]
  have e₂ : ∀ i j, FreeAlgebra.ι K i * monomial (j :: l) = monomial (i :: j :: l) := fun i j => by
    simp [monomial]
  have e₃ : ∀ i j k, FreeAlgebra.ι K i * monomial (j :: k :: l) = monomial (i :: j :: k :: l) :=
    fun i j k => by simp [monomial]
  cases h with
  | quadratic i =>
    simp only [mul_assoc, e₁, e₂, add_mul, smul_mul_assoc, one_mul, map_add, map_smul,
      wordFunctional_monomial, smul_eq_mul, hquad]
  | comm i j hij =>
    simp only [mul_assoc, e₁, e₂, wordFunctional_monomial]
    exact hcomm m i j l hij
  | braid i j hij =>
    simp only [mul_assoc, e₁, e₂, e₃, wordFunctional_monomial]
    exact hbraid m i j l hij

/-- The functional on the Hecke algebra of a function of positive words with its relations. -/
def heckeFunctional (m : ℕ) : HeckeAlgebra z 1 (m + 1) →ₗ[K] K :=
  HeckeAlgebra.descend (wordFunctional D m) (wordFunctional_mul_comm D hrot m)
    fun _ _ h => wordFunctional_rel D hquad hcomm hbraid m h

include hrot hquad hcomm hbraid in
/-- A function of positive words with the relations that vanishes on the word of one strand and
when a strand is added, and is kept by stabilisation, is zero. -/
theorem eq_zero_of_relations
    (hstab : ∀ m (l : List (Fin (m + 1 - 1))),
      D (m + 1) (Fin.last m :: l.map Fin.castSucc) = D m l)
    (hsplit : ∀ m (l : List (Fin (m + 1 - 1))), D (m + 1) (l.map Fin.castSucc) = 0) (hone : D 0 [] =
        0)
    (m : ℕ) (l : List (Fin (m + 1 - 1))) : D m l = 0 := by
  set Φ := heckeFunctional D hrot hquad hcomm hbraid with hΦ
  have hmk : ∀ m x, Φ m (mk z 1 (m + 1) x) = wordFunctional D m x := fun m x =>
    HeckeAlgebra.descend_mk _ _ _ x
  suffices h : ∀ x, Φ m x = 0 by rw [← wordFunctional_monomial D m l, ← hmk, h]
  clear l
  induction m with
  | zero =>
    intro x
    induction x using HeckeAlgebra.induction_coset with
    | word k y =>
      obtain ⟨r, rfl⟩ := (HeckeAlgebra.zeroEquiv z (1 : K)).symm.surjective y
      rw [show (HeckeAlgebra.zeroEquiv z (1 : K)).symm r = r • 1 from
        Algebra.algebraMap_eq_smul_one r, show (k : ℕ) = 0 by omega, HeckeAlgebra.cosetWord_self,
        one_mul, map_smul, map_one, map_smul, ← map_one (mk z (1 : K) (0 + 1)), hmk,
        show (1 : FreeAlgebra K (Fin (0 + 1 - 1))) = monomial [] from rfl,
        wordFunctional_monomial, hone, smul_zero]
    | add u v hu hv => rw [map_add, hu, hv, add_zero]
  | succ m ih =>
    intro x
    induction x using HeckeAlgebra.induction_coset with
    | word k y =>
      induction k using Fin.lastCases with
      | last =>
        simp only [Fin.val_last, HeckeAlgebra.cosetWord_self, one_mul]
        obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective K (HeckeAlgebra.Rel z 1 (m + 1)) y
        refine linearMap_ext_monomial (f := (Φ (m + 1)).comp
          ((ofLE (m + 1).le_succ).toLinearMap.comp (mk z 1 (m + 1)).toLinearMap)) (f' := 0)
          (fun l => ?_) y
        simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
          ofLE_mk_monomial, hmk, wordFunctional_monomial, hsplit, LinearMap.zero_apply]
      | cast k =>
        rw [Fin.val_castSucc,
          HeckeAlgebra.cosetWord_eq_lowerWord_mul (Nat.le_of_lt_succ k.isLt),
          mul_assoc, show ∀ u v, Φ (m + 1) (u * v) = Φ (m + 1) (v * u) from
            HeckeAlgebra.descend_mul_comm _ _ _, mul_assoc, ← map_mul,
          ← HeckeAlgebra.T_last_eq_gen]
        set y' := y * HeckeAlgebra.lowerWord z 1 (m + 1) k
        obtain ⟨y'', hy⟩ := RingQuot.mkAlgHom_surjective K (HeckeAlgebra.Rel z 1 (m + 1)) y'
        have h := linearMap_ext_monomial (f := (Φ (m + 1)).comp
          ((LinearMap.mulLeft K (T z 1 (m + 1 + 1) (Fin.last m))).comp
            ((ofLE (m + 1).le_succ).toLinearMap.comp (mk z 1 (m + 1)).toLinearMap)))
          (f' := (Φ m).comp (mk z 1 (m + 1)).toLinearMap) (fun l => by
            simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
              LinearMap.mulLeft_apply, ofLE_mk_monomial, T, ← map_mul, hmk]
            have e : ∀ (i : Fin (m + 1 + 1 - 1)) u, FreeAlgebra.ι K i * monomial u =
                monomial (i :: u) := fun i u => by simp [monomial]
            rw [e, wordFunctional_monomial, wordFunctional_monomial, hstab]) y''
        simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
          LinearMap.mulLeft_apply] at h
        rw [← hy]
        exact h.trans (ih _)
    | add u v hu hv => rw [map_add, hu, hv, add_zero]

end Canon.BraidWord
