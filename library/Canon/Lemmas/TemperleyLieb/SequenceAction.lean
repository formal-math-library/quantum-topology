/-
The action of Temperley–Lieb diagrams on functions of coloured sequences.
-/
import Canon.Lemmas.TemperleyLieb.TensorLaws

/-!
# Diagrams acting on functions of coloured sequences

For a finite set `C` of colours the diagrams on any number of strands act together on the functions
of infinite sequences of colours, each by its colouring matrix on the first places.  A closed loop
is worth the number of colours, and a strand on the right of a diagram does not change its action.

## Main definition

* `TemperleyLiebB.sequenceAction`: the action of a diagram.

## Main results

* `TemperleyLiebB.sequenceAction_mul`, `TemperleyLiebB.sequenceAction_tensor_id`,
  `TemperleyLiebB.sequenceAction_id_zero`: products, strands on the right and the empty diagram.
* `TemperleyLiebB.sequenceAction_injective`: two colours tell the diagrams of one size apart.
-/

noncomputable section

namespace TemperleyLiebB

variable {C : Type*} {m n : ℕ}

/-- The sequence that begins with `X` and goes on as `W`. -/
def prependColours (X : Fin m → C) (W : ℕ → C) (j : ℕ) : C :=
  if h : j < m then X ⟨j, h⟩ else W (j - m)

theorem prependColours_left (X : Fin m → C) (W : ℕ → C) :
    (fun i : Fin m => prependColours X W i) = X := by
  funext i
  simp [prependColours]

theorem prependColours_right (X : Fin m → C) (W : ℕ → C) :
    (fun i => prependColours X W (m + i)) = W := by
  funext i
  simp [prependColours]

variable [Fintype C] {k : Type*} [CommRing k]

variable (C k) in
/-- A diagram acts by its colouring matrix on the first places of a sequence. -/
def sequenceAction (a : Diagram m n) : Module.End k ((ℕ → C) → k) where
  toFun φ Z := ∑ X : Fin m → C,
    (colMatrix C a.1 X (fun i => Z i) : k) * φ (prependColours X fun i => Z (n + i))
  map_add' φ ψ := by
    funext Z
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' r φ := by
    funext Z
    simp [Finset.mul_sum, mul_left_comm]

theorem sequenceAction_apply (a : Diagram m n) (φ : (ℕ → C) → k) (Z : ℕ → C) :
    sequenceAction C k a φ Z = ∑ X : Fin m → C,
      (colMatrix C a.1 X (fun i => Z i) : k) * φ (prependColours X fun i => Z (n + i)) :=
  rfl

/-- Actions multiply by stacking, a closed loop being worth the number of colours. -/
theorem sequenceAction_mul [Nonempty C] {l p : ℕ} (a : Diagram l m) (b : Diagram m p) :
    sequenceAction C k b * sequenceAction C k a =
      (Fintype.card C : k) ^ a.loops b • sequenceAction C k (a.comp b) := by
  refine LinearMap.ext fun φ => funext fun Z => ?_
  rw [Module.End.mul_apply, sequenceAction_apply]
  simp only [sequenceAction_apply, prependColours_left, prependColours_right, Finset.mul_sum]
  rw [Finset.sum_comm, LinearMap.smul_apply, Pi.smul_apply, sequenceAction_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  have h := congrFun (congrFun (colMatrix_mul (C := C) a.isPairing b.isPairing) X)
    (fun i : Fin p => Z i)
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
  have h' := congrArg (fun t : ℕ => (t : k) * φ (prependColours X fun i => Z (p + i))) h
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_mul] at h'
  rw [← mul_assoc]
  exact (Finset.sum_congr rfl fun Y _ => by ring).trans h'

/-- A strand on the right does not change the action of a diagram. -/
theorem sequenceAction_tensor_id (a : Diagram m n) :
    sequenceAction C k (a.tensor (Diagram.id 1)) = sequenceAction C k a := by
  classical
  refine LinearMap.ext fun φ => funext fun Z => ?_
  rw [sequenceAction_apply, sequenceAction_apply]
  simp only [Diagram.tensor, Diagram.id, colMatrix_tensorPartner, colMatrix_idPartner,
    Matrix.one_apply, Nat.cast_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← (Fin.appendEquiv m 1).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.sum_eq_single (fun i : Fin 1 => Z ((Fin.natAdd n i : Fin (n + 1)) : ℕ))]
  · simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_left, Fin.append_right,
      Fin.val_castAdd, if_pos, mul_one]
    refine congrArg (_ * φ ·) (funext fun j => ?_)
    unfold prependColours
    rcases Nat.lt_trichotomy j m with hj | hj | hj
    · rw [dif_pos (by omega), dif_pos hj]
      exact Fin.append_left _ _ ⟨j, hj⟩
    · subst hj
      rw [dif_pos (by omega), dif_neg (lt_irrefl j), Nat.sub_self]
      exact Fin.append_right _ _ (0 : Fin 1)
    · rw [dif_neg (by omega), dif_neg (by omega)]
      exact congrArg Z (by omega)
  · intro c _ hc
    simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_left, Fin.append_right]
    rw [if_neg hc, mul_zero, zero_mul]
  · simp

/-- The empty diagram acts as the identity. -/
theorem sequenceAction_id_zero : sequenceAction C k (Diagram.id 0) = 1 := by
  classical
  refine LinearMap.ext fun φ => funext fun Z => ?_
  rw [sequenceAction_apply, Module.End.one_apply, Fintype.sum_unique]
  simp only [Diagram.id, colMatrix_idPartner, Matrix.one_apply]
  rw [if_pos (Subsingleton.elim _ _), Nat.cast_one, one_mul]
  exact congrArg φ (funext fun j => by simp [prependColours])

/-- Two colours tell the diagrams of one size apart. -/
theorem sequenceAction_injective [CharZero k] :
    Function.Injective (sequenceAction Bool k : Diagram m n → Module.End k ((ℕ → Bool) → k)) := by
  classical
  intro a b h
  refine Diagram.ext (colMatrix_injective a.isPairing b.isPairing ?_)
  ext X Y
  have e := congrFun (LinearMap.congr_fun h
    (fun W => if (fun i : Fin m => W i) = X then 1 else 0)) (prependColours Y fun _ => false)
  simp only [sequenceAction_apply, prependColours_left, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
  exact_mod_cast e

end TemperleyLiebB

end
