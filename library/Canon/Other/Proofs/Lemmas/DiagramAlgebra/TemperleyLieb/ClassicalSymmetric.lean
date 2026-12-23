import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ClassicalEquivariance
import Mathlib.GroupTheory.Perm.Sign

/-!
# The idempotent of a handle at `A = -1`

An element from no strands has a tensor on its first strands, on which operators act. The idempotent
of a block makes the tensor symmetric and fixes symmetric tensors, so the combs behind a handle
have symmetric tensors and carrying the handle along a letter acts on them by its matrix.

## Main definitions

* `Canon.blockMap`: an operator on the tensors of a block;
* `Canon.classicalCombVector`: the tensor of a comb;
* `Canon.letterAction`: a letter on the tensors of the handle.

## Main results

* `Canon.letterAction_classicalCombVector`: a letter acts on the combs as the handle is carried;
* `Canon.readBlock_arcCap_mul`: nested caps after a matrix pair with its axis.
-/

noncomputable section

namespace Canon

open Finset Matrix StrandShift

variable {K : Type*} [CommRing K] [Algebra ℂ K] {n m k : ℕ}

/-- An operator from `n` strands to `k` on the tensors. -/
def blockMap (n k : ℕ) (Z : StrandOperator K) :
    ((Fin n → Fin 2) → K) →ₗ[ℂ] ((Fin k → Fin 2) → K) where
  toFun := fun y o => Z (fun s => y (leadingLetters n s)) (prependLetters o fun _ => 0)
  map_add' y z := funext fun _ =>
    congrFun (map_add Z (fun s => y (leadingLetters n s)) fun s => z (leadingLetters n s)) _
  map_smul' c y := funext fun _ =>
    congrFun (LinearMap.map_smul_of_tower Z c fun s => y (leadingLetters n s)) _

/-- The tensor of a composite is the image of the tensor. -/
theorem readBlock_mul {Z : StrandOperator K} (hZ : (classicalStrands K).IsHom n k Z)
    (X : StrandOperator K) : readBlock k (Z * X) = blockMap n k Z (readBlock n X) := by
  funext o
  -- the operator that reads everything behind the block at zeros
  let D : StrandOperator K := LinearMap.funLeft K K fun _ _ => (0 : Fin 2)
  have h := congrFun (LinearMap.congr_fun (hZ D) (X 1)) (prependLetters o fun _ => 0)
  simp only [Module.End.mul_apply, classicalStrands_sh_apply, D, LinearMap.funLeft_apply,
    leadingLetters_prependLetters, trailingLetters_prependLetters] at h
  simp only [readBlock, blockMap, LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply]
  rw [← h]
  refine congrArg (fun ψ => Z ψ _) (funext fun t => ?_)
  rw [classicalStrands_sh_apply]
  rfl

/-- A cap on two strands of a block kills a symmetric tensor. -/
theorem readBlock_sh_cap_mul {i : ℕ} {X : StrandOperator K} (hn : n = i + 2 + k)
    (hX : ∀ (π : Equiv.Perm (Fin n)) o, readBlock n X (o ∘ π) = readBlock n X o) :
    readBlock (i + k) ((classicalStrands K).sh i (classicalStrands K).cap * X) = 0 := by
  subst hn
  funext o
  simp only [readBlock, LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply,
    classicalStrands_sh_apply, classicalStrands_cap_apply, Pi.zero_apply]
  set s := prependLetters o fun _ => (0 : Fin 2)
  let w : Fin 2 → Fin 2 → ℕ → Fin 2 := fun x y =>
    prependLetters (leadingLetters i s) (prependLetters ![x, y] (trailingLetters i s))
  have hw : ∀ x y, X 1 (w x y) = readBlock (i + 2 + k) X (leadingLetters (i + 2 + k) (w x y)) :=
    fun x y => congrArg (X 1) (funext fun p => by
      simp only [w, s, prependLetters, leadingLetters, trailingLetters]
      split_ifs <;> first | rfl | (exfalso; omega))
  have hs : X 1 (w 0 1) = X 1 (w 1 0) := by
    rw [hw, hw, ← hX (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩)]
    refine congrArg _ (funext fun p => ?_)
    obtain ⟨p, hp⟩ := p
    simp only [Function.comp_apply, Equiv.swap_apply_def, Fin.ext_iff, w, prependLetters,
      leadingLetters, trailingLetters]
    rcases (show p = i ∨ p = i + 1 ∨ (p ≠ i ∧ p ≠ i + 1) by omega) with rfl | rfl | ⟨h₁, h₂⟩
    · simp
    · simp
    · simp only [if_neg h₁, if_neg h₂]
      split_ifs <;> first | rfl | (exfalso; omega)
  simp only [Fin.sum_univ_two]
  change -skewForm 0 0 * X 1 (w 0 0) + -skewForm 0 1 * X 1 (w 0 1) +
    (-skewForm 1 0 * X 1 (w 1 0) + -skewForm 1 1 * X 1 (w 1 1)) = 0
  rw [hs]
  simp [skewForm]

/-- The idempotent of a block fixes symmetric tensors. -/
theorem readBlock_projection_mul_of_symmetric (q : ℂˣ) {X : StrandOperator K}
    (hX : ∀ (π : Equiv.Perm (Fin n)) o, readBlock n X (o ∘ π) = readBlock n X o) :
    readBlock n ((classicalStrands K).projection q n * X) = readBlock n X := by
  set S := classicalStrands K
  suffices H : ∀ p ≤ n, readBlock n (S.projection q p * X) = readBlock n X from H n le_rfl
  intro p hp
  induction p with
  | zero => simp
  | succ p ih =>
    rcases p with - | p
    · simp [qInt, qNat, StrandShift.projection]
    · rw [projection_succ', add_mul, map_add, ih (by omega), smul_mul_assoc, map_smul, add_eq_left]
      have hP := (S.isHom_projection q (p + 1)).stable (n - (p + 1))
      rw [show p + 1 + (n - (p + 1)) = n by omega] at hP
      have hcup := ((isHom_cup S).stable (n - p - 2)).sh p
      rw [show p + (0 + (n - p - 2)) = n - 2 by omega, show p + (2 + (n - p - 2)) = n by omega]
        at hcup
      simp only [show p + 1 - 1 = p from rfl]
      rw [mul_assoc, readBlock_mul (hP.mul hcup), show n - 2 = p + (n - p - 2) by omega,
        mul_assoc, readBlock_sh_cap_mul (n := n) (by omega) fun π o => by
          rw [ih (by omega), hX], map_zero, smul_zero]

/-- The idempotent of a block makes its tensor symmetric. -/
theorem readBlock_projection_mul_comp (X : StrandOperator K) (π : Equiv.Perm (Fin n))
    (o : Fin n → Fin 2) :
    readBlock n ((classicalStrands K).projection 1 n * X) (o ∘ π) =
      readBlock n ((classicalStrands K).projection 1 n * X) o := by
  rcases n with - | n
  · rw [Subsingleton.elim (o ∘ π) o]
  set S := classicalStrands K
  set Y := S.projection 1 (n + 1) * X
  have hmem : π ∈ Submonoid.closure
      (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    trivial
  induction hmem using Submonoid.closure_induction generalizing o with
  | one => rfl
  | mul a b _ _ ha hb => rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hb, ha]
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    have hq : ∀ d : ℕ, 0 < d → d < n + 2 → qInt (1 : ℂˣ) d ≠ 0 := fun d hd _ => by
      simp [qInt, qNat, hd.ne']
    have h : S.sh i (blockSwap K 1 1) * Y = Y := by
      have hkill : S.sh i S.cap * Y = 0 := by
        simp only [Y]
        rw [← mul_assoc, S.sh_cap_mul_projection (q := 1) (by norm_num [qInt, qNat]) hq
          (show n + 1 < n + 2 by omega) (by omega), zero_mul]
      rw [← one_add_cup_mul_cap, map_add, map_one, map_mul, add_mul, one_mul, mul_assoc, hkill,
        mul_zero, add_zero]
    conv_rhs => rw [← h]
    simp only [S, readBlock, LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply,
      classicalStrands_sh_apply, blockSwap_apply]
    refine congrArg _ (funext fun p => ?_)
    simp only [swapBlocks, prependLetters, leadingLetters, trailingLetters, Function.comp_apply,
      Equiv.swap_apply_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> first
      | rfl
      | (exfalso; omega)
      | (exact congrArg (fun z => (o z).val) (Fin.ext (by simp; omega)))

variable {g : ℕ} (ρ : Fin g → Matrix.SpecialLinearGroup (Fin 2) K)

/-- The tensor of a comb at `A = -1`, closed by the petals of `ρ`. -/
def classicalCombVector (j : ℕ) (σ : Fin g ⊕ Fin (2 * g - 3) → ℤ) (l : Fin (j + 1)) :
    (Fin j → Fin 2) → K :=
  (classicalPetalModel ρ j).v (petalColours σ)
    ((classicalStrands K).comb ((-1 : ℂˣ) ^ 2) j σ l (2 * g))

/-- A letter acts on the tensors of the handle by its matrix on every factor. -/
def letterAction (j : ℕ) (ℓ : HandleLetter g) : Module.End ℂ ((Fin j → Fin 2) → K) :=
  ((tensorPowerMatrix (Fin j) (letterMatrix ρ ℓ)).mulVecLin).restrictScalars ℂ

/-- The tensors of combs are symmetric. -/
theorem classicalCombVector_comp {j : ℕ} (σ : Fin g ⊕ Fin (2 * g - 3) → ℤ) (l : Fin (j + 1))
    (π : Equiv.Perm (Fin j)) (o : Fin j → Fin 2) :
    classicalCombVector ρ j σ l (o ∘ π) = classicalCombVector ρ j σ l o := by
  set S := classicalStrands K
  obtain ⟨X, hX⟩ : ∃ X, S.comb ((-1 : ℂˣ) ^ 2) j σ l (2 * g) =
      S.projection ((-1 : ℂˣ) ^ 2) j * X := by
    suffices H : ∀ t, ∃ X, S.comb ((-1 : ℂˣ) ^ 2) j σ l t =
        S.projection ((-1 : ℂˣ) ^ 2) j * X from H _
    intro t
    induction t with
    | zero => exact ⟨1, (mul_one _).symm⟩
    | succ t ih =>
      obtain ⟨X, hX⟩ := ih
      exact ⟨X * _, by rw [StrandShift.comb, hX, mul_assoc]⟩
  rw [classicalCombVector, classicalPetalModel_v, hX, ← mul_assoc,
    ← S.isHom_projection ((-1 : ℂˣ) ^ 2) j, mul_assoc, neg_one_sq]
  exact readBlock_projection_mul_comp _ π o

/-- A letter takes the tensor of a comb to that of the handle carried along it, behind the
idempotent of the handle. -/
theorem letterAction_classicalCombVector {j : ℕ} (σ : Fin g ⊕ Fin (2 * g - 3) → ℤ)
    (l : Fin (j + 1)) (ℓ : HandleLetter g) :
    letterAction ρ j ℓ (classicalCombVector ρ j σ l) =
      (classicalPetalModel ρ j).v (ℓ.colours j (petalColours σ))
        ((classicalStrands K).projection ((-1 : ℂˣ) ^ 2) j *
          ((classicalStrands K).letterMove (-1) j (petalColours σ) ℓ *
            (classicalStrands K).comb ((-1 : ℂˣ) ^ 2) j σ l (2 * g))) := by
  set S := classicalStrands K
  have hT : letterAction ρ j ℓ (classicalCombVector ρ j σ l) =
      (classicalPetalModel ρ j).v (ℓ.colours j (petalColours σ))
        (S.letterMove (-1) j (petalColours σ) ℓ * S.comb ((-1 : ℂˣ) ^ 2) j σ l (2 * g)) := by
    rw [classicalPetalModel_letterMove]
    rfl
  rw [hT, classicalPetalModel_v, classicalPetalModel_v]
  conv_rhs => rw [← mul_assoc (S.sh j _), ← S.isHom_projection ((-1 : ℂˣ) ^ 2) j,
    mul_assoc (S.projection _ _)]
  rw [readBlock_projection_mul_of_symmetric]
  intro π o
  rw [← classicalPetalModel_v ρ, ← hT]
  exact tensorPowerMatrix_mulVec_comp (ι := Fin j) _ (classicalCombVector_comp ρ σ l) π o

/-- Nested caps pair the letters of a block with those of the next, read from the far end. -/
theorem classicalStrands_arcCap_apply : ∀ (x : ℕ) (φ : (ℕ → Fin 2) → K) (s : ℕ → Fin 2),
    (classicalStrands K).arcCap x φ s = ∑ a : Fin x → Fin 2, ∑ b : Fin x → Fin 2,
      (∏ p, -skewForm (a p) (b p)) * φ (prependLetters a (prependLetters (b ∘ Fin.rev) s))
  | 0, φ, s => by simp
  | x + 1, φ, s => by
    rw [arcCap_succ', Module.End.mul_apply, classicalStrands_cap_apply]
    conv_rhs => rw [← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => ?_
    conv_rhs =>
      arg 2; ext a
      rw [← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [classicalStrands_shift_apply, classicalStrands_arcCap_apply x]
    simp only [mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← mul_assoc]
    refine congrArg _ (congrArg φ ?_)
    have h₁ : ∀ t : ℕ → Fin 2, prependLetters (Fin.cons u a : Fin (x + 1) → Fin 2) t =
        prependLetters (fun _ : Fin 1 => u) (prependLetters a t) := fun t => by
      funext i
      rcases i with - | i
      · simp [prependLetters]
      · by_cases h : i < x
        · simp [prependLetters, h, Fin.cons]
        · simp [prependLetters, h]
    have h₂ : prependLetters ((Fin.cons v b : Fin (x + 1) → Fin 2) ∘ Fin.rev) s =
        prependLetters (b ∘ Fin.rev) (prependLetters (fun _ : Fin 1 => v) s) := by
      funext i
      simp only [prependLetters, Function.comp_apply]
      rcases lt_trichotomy i x with h | rfl | h
      · rw [dif_pos (by omega), dif_pos h,
          show (⟨i, by omega⟩ : Fin (x + 1)).rev = Fin.succ (⟨i, h⟩ : Fin x).rev from
            Fin.ext (by simp; omega), Fin.cons_succ]
      · rw [dif_pos (by omega), dif_neg (by omega), dif_pos (by omega),
          show (⟨i, by omega⟩ : Fin (i + 1)).rev = 0 from Fin.ext (by simp), Fin.cons_zero]
      · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), Nat.sub_sub]
    have h₃ : leadingLetters 1 (prependLetters ![u, v] s) = fun _ : Fin 1 => u := by
      funext i
      fin_cases i
      rfl
    have h₄ : trailingLetters 1 (prependLetters ![u, v] s) =
        prependLetters (fun _ : Fin 1 => v) s := by
      funext i
      rcases i with - | i
      · rfl
      · simp [prependLetters, trailingLetters, add_comm 1]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk]
    rw [h₁, h₂, h₃, h₄]

/-- Nested caps after a matrix on the far half of a symmetric tensor pair it with the axis of the
matrix. -/
theorem readBlock_arcCap_mul {m : ℕ} (f : Matrix (Fin 2) (Fin 2) K) (X : StrandOperator K)
    (hX : ∀ (π : Equiv.Perm (Fin (m + m))) o,
      readBlock (m + m) X (o ∘ π) = readBlock (m + m) X o) (o₀ : Fin 0 → Fin 2) :
    readBlock 0 ((classicalStrands K).arcCap m *
        (classicalStrands K).sh m (leadingOperator (strandMatrix (Fin m) f)) * X) o₀ =
      (-1 : K) ^ m * axisPairing m f fun t => readBlock (m + m) X (t ∘ finSumFinEquiv.symm) := by
  set y := readBlock (m + m) X with hy
  simp only [readBlock, LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply,
    classicalStrands_arcCap_apply, classicalStrands_sh_apply, leadingLetters_prependLetters,
    trailingLetters_prependLetters, leadingOperator_apply, strandMatrix, transpose_apply,
    tensorPowerMatrix]
  have hz : prependLetters o₀ (fun _ => (0 : Fin 2)) = fun _ => 0 := by
    funext p; simp [prependLetters]
  rw [hz]
  have hval : ∀ a u : Fin m → Fin 2,
      X 1 (prependLetters a (prependLetters u fun _ => 0)) = y (Fin.append a u) := fun a u => by
    rw [hy, ← prependLetters_append]
    rfl
  simp only [hval]
  rw [axisPairing_apply, mul_sum, ← (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_sum]
  rw [sum_comm, ← (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Fin 2))).sum_comp]
  refine sum_congr rfl fun u _ => ?_
  simp only [Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr]
  have hsym : y (Fin.append a (u ∘ Fin.rev)) =
      y (Sum.elim a u ∘ finSumFinEquiv.symm) := by
    rw [← hX (finSumFinEquiv.permCongr (Equiv.sumCongr (Equiv.refl _) Fin.revPerm))]
    refine congrArg y (funext fun p => ?_)
    obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective p
    rw [Function.comp_apply, Function.comp_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rcases p with p | p
    · simp
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right,
        Fin.append_right, Sum.elim_inr]
      simp
  have e : (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Fin 2))) u = u ∘ Fin.rev := by
    funext p; simp
  rw [e, ← hsym, ← mul_assoc]
  simp only [← mul_assoc, ← sum_mul]
  congr 1
  rw [show (-1 : K) ^ m = ∏ _p : Fin m, (-1 : K) by simp, ← prod_mul_distrib]
  simp only [axisForm, mul_apply, neg_one_mul, ← sum_neg_distrib, prod_univ_sum,
    Fintype.piFinset_univ]
  refine sum_congr rfl fun b _ => ?_
  rw [← Equiv.prod_comp Fin.revPerm fun p => f ((b ∘ Fin.rev) p) ((u ∘ Fin.rev) p),
    ← prod_mul_distrib]
  exact prod_congr rfl fun p _ => by simp

end Canon

end
