/-
The graphical vectors of quantum `sl₂` in the tensor powers of the fundamental weight module.
-/
import Canon.QuantumSl2.GraphicalBasis
import Canon.Lemmas.QuantumSl2.GraphicalWords
import Canon.Lemmas.QuantumSl2.TensorVector

/-!
# Graphical vectors in the tensor powers of the fundamental module

The basis of the `m`-th tensor power `V^{⊗m}` of the fundamental weight module `V` of quantum
`sl₂` is indexed by the tuples `(x₀, (x₁, (⋯, (x_{m-1}, ()))))` of indices `0`, `1` of the basis
vectors `v₀`, `v₁` of the factors, the first factor first.

## Main definitions

* `QuantumSl2.revWord q m`: the bijection from the basis of `V^{⊗m}` to the words of length `m`
  that reads the factors from the right, and `Spider.CrossinglessMatching.reverse`, the matching
  read from the right.

## Main results

* `QuantumSl2.tensorPow_E_mulVec`, `QuantumSl2.tensorPow_F_mulVec`: read from the right, the
  generators `E` and `F` on `V^{⊗m}` are the operators `WordModel.raiseOp` and
  `WordModel.lowerOp` on the functions on words.
* `QuantumSl2.matchingVector_mem_invariants`: the vector `matchingVector q a` is invariant.
-/

namespace Spider.CrossinglessMatching

variable {m : ℕ}

/-- The crossingless matching read from the right: `i` and `j` are matched when the `i`-th and
the `j`-th points from the right were. -/
def reverse (a : CrossinglessMatching m) : CrossinglessMatching m where
  partner i := Fin.rev (a.partner (Fin.rev i))
  involutive i := by
    show Fin.rev (a.partner (Fin.rev (Fin.rev (a.partner (Fin.rev i))))) = i
    rw [Fin.rev_rev, a.involutive, Fin.rev_rev]
  ne_self i h := a.ne_self (Fin.rev i) ((Fin.rev_rev _).symm.trans (congrArg Fin.rev h))
  noncrossing i j := by
    rintro ⟨h1, h2, h3⟩
    refine a.noncrossing (a.partner (Fin.rev j)) (a.partner (Fin.rev i))
      ⟨Fin.rev_lt_rev.1 h3, ?_, ?_⟩
    · rw [a.involutive]
      exact Fin.rev_lt_rev.1 (by rw [Fin.rev_rev]; exact h2)
    · rw [a.involutive, a.involutive]
      exact Fin.rev_lt_rev.2 h1

theorem reverse_partner (a : CrossinglessMatching m) (i : Fin m) :
    a.reverse.partner i = Fin.rev (a.partner (Fin.rev i)) := rfl

theorem reverse_reverse (a : CrossinglessMatching m) : a.reverse.reverse = a := by
  ext i
  rw [reverse_partner, reverse_partner, Fin.rev_rev, Fin.rev_rev]

end Spider.CrossinglessMatching

namespace QuantumSl2

open CategoryTheory MonoidalCategory WordModel

universe u

variable {k : Type u} [Field k] (q : kˣ)

/-- The basis vector `v_x ⊗ s` of the `(m + 1)`-st tensor power of the fundamental module, for a
basis vector `s` of the `m`-th tensor power. -/
def idxCons (m : ℕ) (x : Fin 2) (s : (BraidRep.tensorPow (stdModule q) m).ι) :
    (BraidRep.tensorPow (stdModule q) (m + 1)).ι :=
  (x, s)

/-- Every basis vector of the `(m + 1)`-st tensor power is some `v_x ⊗ s`. -/
theorem idx_succ_forall {m : ℕ} {P : (BraidRep.tensorPow (stdModule q) (m + 1)).ι → Prop} :
    (∀ s, P s) ↔ ∀ x s, P (idxCons q m x s) :=
  ⟨fun h _ _ => h _, fun h s => h s.1 s.2⟩

theorem tensorLetter_cons (m : ℕ) (x : Fin 2) (s : (BraidRep.tensorPow (stdModule q) m).ι) :
    tensorLetter q (m + 1) (idxCons q m x s) = Fin.cons x (tensorLetter q m s) := rfl

/-- The word of a basis vector of the `m`-th tensor power, read from the right: its last letter
is the index of the first factor. -/
def revWord : ∀ m : ℕ, (BraidRep.tensorPow (stdModule q) m).ι → Fin m → Fin 2
  | 0, _ => Fin.elim0
  | m + 1, s => Fin.snoc (revWord m s.2) s.1

/-- The basis vector of the `m`-th tensor power with a given word read from the right. -/
def ofRevWord : ∀ m : ℕ, (Fin m → Fin 2) → (BraidRep.tensorPow (stdModule q) m).ι
  | 0, _ => ()
  | m + 1, w => idxCons q m (w (Fin.last m)) (ofRevWord m (Fin.init w))

theorem revWord_cons (m : ℕ) (x : Fin 2) (s : (BraidRep.tensorPow (stdModule q) m).ι) :
    revWord q (m + 1) (idxCons q m x s) = Fin.snoc (revWord q m s) x := rfl

theorem ofRevWord_snoc (m : ℕ) (w : Fin m → Fin 2) (x : Fin 2) :
    ofRevWord q (m + 1) (Fin.snoc w x) = idxCons q m x (ofRevWord q m w) := by
  show idxCons q m ((Fin.snoc w x : Fin (m + 1) → Fin 2) (Fin.last m))
    (ofRevWord q m (Fin.init (Fin.snoc w x : Fin (m + 1) → Fin 2))) = _
  rw [Fin.snoc_last, Fin.init_snoc]

theorem revWord_ofRevWord : ∀ (m : ℕ) (w : Fin m → Fin 2), revWord q m (ofRevWord q m w) = w
  | 0, w => funext fun i => i.elim0
  | m + 1, w => by
    show Fin.snoc (revWord q m (ofRevWord q m (Fin.init w))) (w (Fin.last m)) = w
    rw [revWord_ofRevWord m, Fin.snoc_init_self]

theorem ofRevWord_revWord : ∀ (m : ℕ) (s : (BraidRep.tensorPow (stdModule q) m).ι),
    ofRevWord q m (revWord q m s) = s
  | 0, _ => rfl
  | m + 1, s => by
    revert s
    rw [idx_succ_forall]
    intro x s
    rw [revWord_cons, ofRevWord_snoc, ofRevWord_revWord m]

/-- The bijection from the basis of the `m`-th tensor power to the words of length `m`, read from
the right. -/
def revWordEquiv (m : ℕ) : (BraidRep.tensorPow (stdModule q) m).ι ≃ (Fin m → Fin 2) where
  toFun := revWord q m
  invFun := ofRevWord q m
  left_inv := ofRevWord_revWord q m
  right_inv := revWord_ofRevWord q m

/-- Read from the right, the letters of a basis vector are those of its word. -/
theorem tensorLetter_eq_revWord : ∀ (m : ℕ) (s : (BraidRep.tensorPow (stdModule q) m).ι)
    (i : Fin m), tensorLetter q m s i = revWord q m s (Fin.rev i)
  | 0, _, i => i.elim0
  | m + 1, s, i => by
    revert s
    rw [idx_succ_forall]
    intro x s
    rw [tensorLetter_cons, revWord_cons]
    induction i using Fin.cases with
    | zero => rw [Fin.cons_zero, Fin.rev_zero, Fin.snoc_last]
    | succ i => rw [Fin.cons_succ, Fin.rev_succ, Fin.snoc_castSucc, tensorLetter_eq_revWord m]

/-- The weight of a basis vector of the `m`-th tensor power is the weight of its word. -/
theorem tensorPow_wt : ∀ (m : ℕ) (s : (BraidRep.tensorPow (stdModule q) m).ι),
    (BraidRep.tensorPow (stdModule q) m).wt s = totalWeight (revWord q m s)
  | 0, _ => by
    show (0 : ℤ) = totalWeight _
    rw [totalWeight, Finset.univ_eq_empty, Finset.sum_empty]
  | m + 1, s => by
    revert s
    rw [idx_succ_forall]
    intro x s
    rw [revWord_cons, totalWeight_snoc, ← tensorPow_wt m s]
    show (stdModule q).wt x + (BraidRep.tensorPow (stdModule q) m).wt s = _
    rw [add_comm]
    congr 1
    revert x
    exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩

/-- `E` on `V ⊗ V^{⊗m}`, at a basis vector `v₀ ⊗ s`. -/
theorem tensorPow_succ_E_mulVec_zero (m : ℕ)
    (v : (BraidRep.tensorPow (stdModule q) (m + 1)).ι → k)
    (s : (BraidRep.tensorPow (stdModule q) m).ι) :
    (BraidRep.tensorPow (stdModule q) (m + 1)).E.mulVec v (idxCons q m 0 s) =
      qpow q ((BraidRep.tensorPow (stdModule q) m).wt s) * v (idxCons q m 1 s) +
        (BraidRep.tensorPow (stdModule q) m).E.mulVec (fun t => v (idxCons q m 0 t)) s :=
  WeightModuleB.std_coprod_E_mulVec_zero _ _ v s

/-- `E` on `V ⊗ V^{⊗m}`, at a basis vector `v₁ ⊗ s`. -/
theorem tensorPow_succ_E_mulVec_one (m : ℕ)
    (v : (BraidRep.tensorPow (stdModule q) (m + 1)).ι → k)
    (s : (BraidRep.tensorPow (stdModule q) m).ι) :
    (BraidRep.tensorPow (stdModule q) (m + 1)).E.mulVec v (idxCons q m 1 s) =
      (BraidRep.tensorPow (stdModule q) m).E.mulVec (fun t => v (idxCons q m 1 t)) s :=
  WeightModuleB.std_coprod_E_mulVec_one _ _ v s

/-- `F` on `V ⊗ V^{⊗m}`, at a basis vector `v₀ ⊗ s`. -/
theorem tensorPow_succ_F_mulVec_zero (m : ℕ)
    (v : (BraidRep.tensorPow (stdModule q) (m + 1)).ι → k)
    (s : (BraidRep.tensorPow (stdModule q) m).ι) :
    (BraidRep.tensorPow (stdModule q) (m + 1)).F.mulVec v (idxCons q m 0 s) =
      ((q⁻¹ : kˣ) : k) *
        (BraidRep.tensorPow (stdModule q) m).F.mulVec (fun t => v (idxCons q m 0 t)) s :=
  WeightModuleB.std_coprod_F_mulVec_zero _ v s

/-- `F` on `V ⊗ V^{⊗m}`, at a basis vector `v₁ ⊗ s`. -/
theorem tensorPow_succ_F_mulVec_one (m : ℕ)
    (v : (BraidRep.tensorPow (stdModule q) (m + 1)).ι → k)
    (s : (BraidRep.tensorPow (stdModule q) m).ι) :
    (BraidRep.tensorPow (stdModule q) (m + 1)).F.mulVec v (idxCons q m 1 s) =
      v (idxCons q m 0 s) + (q : k) *
        (BraidRep.tensorPow (stdModule q) m).F.mulVec (fun t => v (idxCons q m 1 t)) s :=
  WeightModuleB.std_coprod_F_mulVec_one _ v s

theorem lastOp_comp_ofRevWord (m : ℕ) (v : (BraidRep.tensorPow (stdModule q) (m + 1)).ι → k)
    (y : Fin 2) :
    lastOp m y (fun w => v (ofRevWord q (m + 1) w)) =
      fun w => v (idxCons q m y (ofRevWord q m w)) :=
  funext fun w => by rw [lastOp_apply, ofRevWord_snoc]

/-- Read from the right, the generator `E` on the `m`-th tensor power of the fundamental module
is the operator `raiseOp` on the functions on words. -/
theorem tensorPow_E_mulVec : ∀ (m : ℕ) (v : (BraidRep.tensorPow (stdModule q) m).ι → k)
    (s : (BraidRep.tensorPow (stdModule q) m).ι),
    (BraidRep.tensorPow (stdModule q) m).E.mulVec v s =
      raiseOp q m (fun w => v (ofRevWord q m w)) (revWord q m s)
  | 0, v, s => by
    have h1 : (BraidRep.tensorPow (stdModule q) 0).E.mulVec v s = 0 :=
      congrFun (Matrix.zero_mulVec (v : Unit → k)) s
    have h2 : raiseOp q 0 (fun w => v (ofRevWord q 0 w)) (revWord q 0 s) = 0 := by
      rw [raiseOp_apply, Finset.univ_eq_empty, Finset.sum_empty]
    exact h1.trans h2.symm
  | m + 1, v, s => by
    revert s
    rw [idx_succ_forall, Fin.forall_fin_two]
    constructor
    · intro s
      have h := congrFun (lastOp_zero_raiseOp q m (fun w => v (ofRevWord q (m + 1) w)))
        (revWord q m s)
      rw [lastOp_apply, Pi.add_apply, diagOp_apply, lastOp_comp_ofRevWord,
        lastOp_comp_ofRevWord] at h
      beta_reduce at h
      rw [ofRevWord_revWord] at h
      rw [revWord_cons, h, tensorPow_succ_E_mulVec_zero, tensorPow_E_mulVec m, tensorPow_wt,
        add_comm]
    · intro s
      have h := congrFun (lastOp_one_raiseOp q m (fun w => v (ofRevWord q (m + 1) w)))
        (revWord q m s)
      rw [lastOp_apply, lastOp_comp_ofRevWord] at h
      rw [revWord_cons, h, tensorPow_succ_E_mulVec_one, tensorPow_E_mulVec m]

/-- Read from the right, the generator `F` on the `m`-th tensor power of the fundamental module
is the operator `lowerOp` on the functions on words. -/
theorem tensorPow_F_mulVec : ∀ (m : ℕ) (v : (BraidRep.tensorPow (stdModule q) m).ι → k)
    (s : (BraidRep.tensorPow (stdModule q) m).ι),
    (BraidRep.tensorPow (stdModule q) m).F.mulVec v s =
      lowerOp q m (fun w => v (ofRevWord q m w)) (revWord q m s)
  | 0, v, s => by
    have h1 : (BraidRep.tensorPow (stdModule q) 0).F.mulVec v s = 0 :=
      congrFun (Matrix.zero_mulVec (v : Unit → k)) s
    have h2 : lowerOp q 0 (fun w => v (ofRevWord q 0 w)) (revWord q 0 s) = 0 := by
      rw [lowerOp_apply, Finset.univ_eq_empty, Finset.sum_empty]
    exact h1.trans h2.symm
  | m + 1, v, s => by
    revert s
    rw [idx_succ_forall, Fin.forall_fin_two]
    constructor
    · intro s
      have h := congrFun (lastOp_lowerOp q m 0 (fun w => v (ofRevWord q (m + 1) w)))
        (revWord q m s)
      rw [lastOp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lastOp_comp_ofRevWord,
        if_neg (by decide), Pi.zero_apply, add_zero] at h
      rw [revWord_cons, h, tensorPow_succ_F_mulVec_zero, tensorPow_F_mulVec m]
      congr 1
      rw [qpow, show -letterWeight 0 = (-1 : ℤ) from rfl, zpow_neg_one]
    · intro s
      have h := congrFun (lastOp_lowerOp q m 1 (fun w => v (ofRevWord q (m + 1) w)))
        (revWord q m s)
      rw [lastOp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lastOp_comp_ofRevWord,
        if_pos rfl, lastOp_comp_ofRevWord] at h
      beta_reduce at h
      rw [ofRevWord_revWord] at h
      rw [revWord_cons, h, tensorPow_succ_F_mulVec_one, tensorPow_F_mulVec m, add_comm]
      congr 2
      rw [qpow, show -letterWeight 1 = (1 : ℤ) from rfl, zpow_one]

theorem cupEntry_eq_cupCoeff (x y : Fin 2) : cupEntry q x y = cupCoeff q y x := by
  unfold cupEntry cupCoeff
  simp only [and_comm]

/-- Read from the right, the vector of a matching is the function `arcCoeff` of the matching read
from the right. -/
theorem matchingVector_eq_arcCoeff {m : ℕ} (a : Spider.CrossinglessMatching m)
    (s : (BraidRep.tensorPow (stdModule q) m).ι) :
    matchingVector q a s = arcCoeff q a.reverse (revWord q m s) := by
  unfold matchingVector arcCoeff
  refine (Fintype.prod_equiv (Fin.revPerm.trans a.involutive.toPerm) _ _ fun j => ?_).symm
  have hj : (Fin.revPerm.trans a.involutive.toPerm) j = a.partner (Fin.rev j) := rfl
  rw [hj, a.involutive, tensorLetter_eq_revWord, tensorLetter_eq_revWord, Fin.rev_rev,
    cupEntry_eq_cupCoeff, Spider.CrossinglessMatching.reverse_partner]
  refine if_congr ?_ rfl rfl
  rw [← Fin.rev_lt_rev, Fin.rev_rev]

theorem matchingVector_comp_ofRevWord {m : ℕ} (a : Spider.CrossinglessMatching m) :
    (fun w => matchingVector q a (ofRevWord q m w)) = arcCoeff q a.reverse :=
  funext fun w => by rw [matchingVector_eq_arcCoeff, revWord_ofRevWord]

/-- The vector of a crossingless matching is invariant: `E` and `F` kill it and `K` fixes it. -/
theorem matchingVector_mem_invariants {m : ℕ} (a : Spider.CrossinglessMatching m) :
    matchingVector q a ∈ (BraidRep.tensorPow (stdModule q) m).invariants := by
  refine (WeightModuleB.mem_ker_inf_iff _ _).2 ⟨funext fun s => ?_, funext fun s => ?_,
    funext fun s => ?_⟩
  · rw [tensorPow_E_mulVec, matchingVector_comp_ofRevWord, raiseOp_arcCoeff, Pi.zero_apply,
      Pi.zero_apply]
  · rw [tensorPow_F_mulVec, matchingVector_comp_ofRevWord, lowerOp_arcCoeff, Pi.zero_apply,
      Pi.zero_apply]
  · rw [WeightModuleB.K_mulVec]
    by_cases h : matchingVector q a s = 0
    · rw [h, mul_zero]
    · rw [tensorPow_wt, totalWeight_eq_zero_of_arcCoeff_ne_zero q a.reverse
        (by rw [← matchingVector_eq_arcCoeff]; exact h), zpow_zero, Units.val_one, one_mul]

end QuantumSl2
