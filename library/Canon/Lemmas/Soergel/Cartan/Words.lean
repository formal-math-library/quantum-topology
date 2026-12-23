import Canon.Lemmas.Coxeter.BraidWordRel
import Canon.Lemmas.Soergel.Normalisation
import Canon.Lemmas.Soergel.Cartan.Inverse

/-!
# Rouquier complexes of words of a Cartan datum

* `Soergel.htpyEquiv_rouquierCartan_append`: concatenation of words is the tensor product.
* `Soergel.rouquierCartan_htpyEquiv_of_mk_eq`: if the complexes of the two alternating words of
  every braid relation are homotopy equivalent, then so are the complexes of any two words of the
  same braid.
* `Soergel.htpyEquiv_rouquierCartan_shift_append`, `Soergel.rouquierCartan_shift_of_mk_eq`: the
  same two statements for the complexes with homological degree lowered by the exponent sum.
-/

noncomputable section

namespace Soergel

open BimoduleComplex

variable (k : Type) [Field k] [CharZero k] {n : ℕ} (C : QuantumGroup.CartanDatum (Fin n))

/-- The exponent sum of a word in the generators and their inverses. -/
def wordExponent {B : Type*} (w : List (B × Bool)) : ℤ :=
  (w.map fun x => if x.2 then 1 else -1).sum

omit [CharZero k] in
/-- The exponent sum of a word only depends on its braid. -/
theorem wordExponent_eq_of_mk_eq {B : Type*} (M : CoxeterMatrix B) {w w' : List (B × Bool)}
    (h : PresentedGroup.mk M.braidRelationsSet (FreeGroup.mk w) =
      PresentedGroup.mk M.braidRelationsSet (FreeGroup.mk w')) :
    wordExponent w = wordExponent w' := by
  have hfold : ∀ v : List (B × Bool),
      v.foldr (fun x acc => (if x.2 then (1 : ℤ) else -1) + acc) 0 = wordExponent v := by
    intro v
    induction v with
    | nil => rfl
    | cons x v ih => rw [List.foldr_cons, ih]; rfl
  have hlen : ∀ l : List B,
      (l.map fun b => (b, true)).foldr (fun x acc => (if x.2 then (1 : ℤ) else -1) + acc) (0 : ℤ) =
        (l.length : ℤ) := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [List.map_cons, List.foldr_cons, ih, List.length_cons, Nat.cast_succ]
      simp [add_comm]
  have e := CoxeterMatrix.BraidGroup.foldr_rel_of_mk_eq M (fun a b : ℤ => a = b) (· + ·) 0
    (fun _ => (1 : ℤ)) (fun _ => -1) eq_equivalence (fun _ _ _ _ h h' => h ▸ h' ▸ rfl)
    add_assoc zero_add add_zero (fun _ => rfl) (fun _ => rfl)
    (fun i i' _ => by
      rw [hlen, hlen, CoxeterMatrix.alternatingWordFrom_length,
        CoxeterMatrix.alternatingWordFrom_length]) h
  rwa [hfold, hfold] at e

/-- Concatenation of words is the tensor product of their Rouquier complexes. -/
theorem htpyEquiv_rouquierCartan_append (w w' : List (Fin n × Bool)) :
    HtpyEquiv (rouquierCartan k (C.rootRealization k) (w ++ w'))
      ((rouquierCartan k (C.rootRealization k) w).tensor
          (rouquierCartan k (C.rootRealization k) w')) := by
  induction w with
  | nil => exact (HtpyEquiv.leftUnit _).symm
  | cons x w ih => exact ((HtpyEquiv.refl _).tensor ih).trans (HtpyEquiv.assoc _ _ _).symm

/-- Words of the same braid have homotopy equivalent Rouquier complexes, given the braid
relations. -/
theorem rouquierCartan_htpyEquiv_of_mk_eq
    (hbraid : ∀ i j, i ≠ j → HtpyEquiv
      (rouquierCartan k (C.rootRealization k)
        ((CoxeterMatrix.alternatingWordFrom i j (C.coxeterMatrix i j)).map fun b => (b, true)))
      (rouquierCartan k (C.rootRealization k)
        ((CoxeterMatrix.alternatingWordFrom j i (C.coxeterMatrix i j)).map fun b => (b, true))))
    {w w' : List (Fin n × Bool)}
    (h : PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w) =
      PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w')) :
    HtpyEquiv (rouquierCartan k (C.rootRealization k) w) (rouquierCartan k (C.rootRealization k) w')
        :=
  CoxeterMatrix.BraidGroup.foldr_rel_of_mk_eq C.coxeterMatrix HtpyEquiv BimoduleComplex.tensor
    (regular k n) (cartanPositive k (C.rootRealization k)) (cartanNegative k (C.rootRealization k))
    ⟨HtpyEquiv.refl, HtpyEquiv.symm, HtpyEquiv.trans⟩
    (fun _ _ _ _ h1 h2 => h1.tensor h2) HtpyEquiv.assoc HtpyEquiv.leftUnit HtpyEquiv.rightUnit
    (cartanPositive_tensor_cartanNegative k C) (cartanNegative_tensor_cartanPositive k C)
    hbraid h

omit [CharZero k] in
/-- The exponent sum is additive. -/
theorem wordExponent_append' {B : Type*} (w w' : List (B × Bool)) :
    wordExponent (w ++ w') = wordExponent w + wordExponent w' := by
  simp [wordExponent]

/-- Lowered by the exponent sum, concatenation of words is still the tensor product. -/
theorem htpyEquiv_rouquierCartan_shift_append (w w' : List (Fin n × Bool)) :
    HtpyEquiv ((rouquierCartan k (C.rootRealization k) (w ++ w')).shift 0 (-wordExponent (w ++ w')))
      (((rouquierCartan k (C.rootRealization k) w).shift 0 (-wordExponent w)).tensor
        ((rouquierCartan k (C.rootRealization k) w').shift 0 (-wordExponent w'))) :=
  ((htpyEquiv_rouquierCartan_append k C w w').shift _ _).trans
    (HtpyEquiv.shift_tensor_shift _ _ _ _ _ _ (add_zero 0)
      (by rw [wordExponent_append']; ring)).symm

/-- Lowered by the exponent sum, words of the same braid still have homotopy equivalent complexes,
given the braid relations. -/
theorem rouquierCartan_shift_of_mk_eq
    (hbraid : ∀ i j, i ≠ j → HtpyEquiv
      (rouquierCartan k (C.rootRealization k)
        ((CoxeterMatrix.alternatingWordFrom i j (C.coxeterMatrix i j)).map fun b => (b, true)))
      (rouquierCartan k (C.rootRealization k)
        ((CoxeterMatrix.alternatingWordFrom j i (C.coxeterMatrix i j)).map fun b => (b, true))))
    {w w' : List (Fin n × Bool)}
    (h : PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w) =
      PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w')) :
    HtpyEquiv ((rouquierCartan k (C.rootRealization k) w).shift 0 (-wordExponent w))
      ((rouquierCartan k (C.rootRealization k) w').shift 0 (-wordExponent w')) := by
  rw [wordExponent_eq_of_mk_eq C.coxeterMatrix h]
  exact (rouquierCartan_htpyEquiv_of_mk_eq k C hbraid h).shift _ _

end Soergel
