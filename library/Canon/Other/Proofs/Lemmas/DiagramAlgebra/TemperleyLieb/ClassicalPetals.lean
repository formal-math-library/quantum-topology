import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ClassicalStrands
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.TwistedPetals
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The petal model of matrices of determinant one

Closing the petal `i` of a row by the invariant form twisted by a matrix `ρ i` of determinant one
gives a petal model with values in the tensors on the strands of the block in front. Carrying the
block along the loop round the hole `i` then acts on the tensors by `ρ i` on every factor, so the
block carried along a word of letters acts by the image of the word.

## Main definitions

* `Canon.classicalPetalModel`: the model;
* `Canon.petalTwist`: the closing of a petal.

## Main results

* `Canon.classicalPetalModel_letterMove`: a letter acts by its matrix on every factor.
-/

noncomputable section

namespace Canon

open Finset Matrix StrandShift

variable {K : Type*} [CommRing K] [Algebra ℂ K] {g j : ℕ}

/-- The closing of two strands by a form. -/
def formCap (M : Matrix (Fin 2) (Fin 2) K) : StrandOperator K :=
  leadingOperator (n := 2) (m := 0) (Matrix.of fun a _ => M (a 0) (a 1))

/-- The operator of a matrix on one strand. -/
def strandMatrix (ι : Type*) [Fintype ι] (f : Matrix (Fin 2) (Fin 2) K) :
    Matrix (ι → Fin 2) (ι → Fin 2) K :=
  (tensorPowerMatrix ι f)ᵀ

omit [Algebra ℂ K] in
theorem formCap_apply (M : Matrix (Fin 2) (Fin 2) K) (φ : (ℕ → Fin 2) → K)
    (s : ℕ → Fin 2) :
    formCap M φ s = ∑ x, ∑ y, M x y * φ (prependLetters ![x, y] s) := by
  simp only [formCap, leadingOperator_apply, trailingLetters_zero]
  exact sum_letters_pair fun a => M (a 0) (a 1) * φ (prependLetters a s)

theorem classicalStrands_cup_apply (φ : (ℕ → Fin 2) → K) (s : ℕ → Fin 2) :
    (classicalStrands K).cup φ s = skewForm (s 0) (s 1) * φ (trailingLetters 2 s) :=
  PlanarMatching.IsSnakePair.leadingOperator_cup_apply φ s

theorem classicalStrands_cap_apply (φ : (ℕ → Fin 2) → K) (s : ℕ → Fin 2) :
    (classicalStrands K).cap φ s = ∑ x, ∑ y, -skewForm x y * φ (prependLetters ![x, y] s) :=
  PlanarMatching.IsSnakePair.leadingOperator_cap_apply φ s

theorem classicalStrands_shift_apply (f : StrandOperator K) (φ : (ℕ → Fin 2) → K)
    (s : ℕ → Fin 2) : (classicalStrands K).shift f φ s =
      f (fun t => φ (prependLetters (leadingLetters 1 s) t)) (trailingLetters 1 s) :=
  classicalStrands_sh_apply 1 f φ s

/-- A form of determinant one is a twist. -/
theorem isTwist_formCap {M : Matrix (Fin 2) (Fin 2) K} (hM : M.det = 1) :
    (classicalStrands K).IsTwist (formCap M) := by
  rw [det_fin_two] at hM
  refine ⟨isHom_leadingOperator _, ?_, ?_⟩
  · refine LinearMap.ext fun φ => funext fun s => ?_
    simp only [Module.End.mul_apply, formCap_apply, classicalStrands_shift_apply,
      classicalStrands_cup_apply, classicalStrands_cap_apply]
    have h : ∀ (a b x y : Fin 2), trailingLetters 2 (prependLetters (leadingLetters 1
        (prependLetters ![a, b] s)) (prependLetters ![x, y] (trailingLetters 1
          (prependLetters ![a, b] s)))) = prependLetters ![y, b] s := fun a b x y =>
      funext fun i => by
        rcases i with - | - | i
        · rfl
        · rfl
        · simp only [trailingLetters, prependLetters, leadingLetters]
          split_ifs <;> first | (exfalso; omega) | (congr 1; omega)
    have h0 : ∀ (a b x y : Fin 2), prependLetters (leadingLetters 1 (prependLetters ![a, b] s))
        (prependLetters ![x, y] (trailingLetters 1 (prependLetters ![a, b] s))) 0 = a :=
      fun _ _ _ _ => rfl
    have h1 : ∀ (a b x y : Fin 2), prependLetters (leadingLetters 1 (prependLetters ![a, b] s))
        (prependLetters ![x, y] (trailingLetters 1 (prependLetters ![a, b] s))) 1 = x :=
      fun _ _ _ _ => rfl
    simp only [h, h0, h1, Fin.sum_univ_two]
    simp [skewForm]
    linear_combination
      (φ (prependLetters ![1, 0] s) - φ (prependLetters ![0, 1] s)) * hM
  · refine LinearMap.ext fun φ => funext fun s => ?_
    simp only [Module.End.mul_apply, formCap_apply, classicalStrands_shift_apply,
      classicalStrands_sh_apply, classicalStrands_cup_apply, classicalStrands_cap_apply]
    have h : ∀ (a b x y : Fin 2), prependLetters (leadingLetters 2 (prependLetters
        (leadingLetters 1
        (prependLetters ![a, b] s)) (prependLetters ![x, y] (trailingLetters 1
          (prependLetters ![a, b] s))))) (trailingLetters 2 (trailingLetters 2 (prependLetters
        (leadingLetters 1 (prependLetters ![a, b] s)) (prependLetters ![x, y] (trailingLetters 1
          (prependLetters ![a, b] s)))))) = prependLetters ![a, x] s := fun a b x y =>
      funext fun i => by
        rcases i with - | - | i
        · rfl
        · rfl
        · simp only [trailingLetters, prependLetters, leadingLetters]
          split_ifs <;> first | (exfalso; omega) | (congr 1; omega)
    have h0 : ∀ (a b x y : Fin 2), trailingLetters 2 (prependLetters (leadingLetters 1
        (prependLetters ![a, b] s)) (prependLetters ![x, y] (trailingLetters 1
          (prependLetters ![a, b] s)))) 0 = y :=
      fun _ _ _ _ => rfl
    have h1 : ∀ (a b x y : Fin 2), trailingLetters 2 (prependLetters (leadingLetters 1
        (prependLetters ![a, b] s)) (prependLetters ![x, y] (trailingLetters 1
          (prependLetters ![a, b] s)))) 1 = b :=
      fun _ _ _ _ => rfl
    simp only [h, h0, h1, Fin.sum_univ_two]
    simp [skewForm]
    linear_combination
      (φ (prependLetters ![1, 0] s) - φ (prependLetters ![0, 1] s)) * hM

/-- The same matrix on each of `j` strands. -/
theorem twistPower_strandMatrix (f : Matrix (Fin 2) (Fin 2) K) : ∀ j : ℕ,
    (classicalStrands K).twistPower (leadingOperator (strandMatrix (Fin 1) f)) j =
      leadingOperator (strandMatrix (Fin j) f)
  | 0 => by
    rw [twistPower, ← leadingOperator_one (n := 0)]
    congr 1
  | j + 1 => by
    rw [twistPower, twistPower_strandMatrix f j]
    refine LinearMap.ext fun φ => funext fun s => ?_
    simp only [Module.End.mul_apply, classicalStrands_shift_apply, leadingOperator_apply,
      strandMatrix, transpose_apply, tensorPowerMatrix, mul_sum]
    conv_rhs => rw [← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type]
    conv_lhs => rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
    refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => ?_
    simp only [Fin.prod_univ_succ, Fin.consEquiv_apply, Equiv.funUnique_symm_apply,
      Fin.cons_zero, Fin.cons_succ, uniqueElim_const, leadingLetters, trailingLetters,
      Finset.univ_unique, prod_singleton, Fin.default_eq_zero, Fin.val_zero, Fin.val_succ,
      mul_assoc]
    refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) (prod_congr rfl fun k _ => ?_) (congrArg φ
      (funext fun i => ?_)))
    · refine congrArg (f · _) ?_
      simp [prependLetters, trailingLetters, add_comm 1]
    · simp only [prependLetters, trailingLetters]
      rcases i with - | i
      · simp
      · rw [dif_neg (show ¬i + 1 < 1 by omega)]
        split_ifs <;> first | (exfalso; omega) | rfl | (congr 1; omega)

variable (ρ : Fin g → Matrix.SpecialLinearGroup (Fin 2) K)

/-- The closing of the petal `i`, the invariant form twisted by `ρ i`. -/
def petalTwist (i : Fin g) : StrandOperator K :=
  formCap (-((ρ i : Matrix (Fin 2) (Fin 2) K)ᵀ * skewForm))

theorem isTwist_petalTwist (i : Fin g) : (classicalStrands K).IsTwist (petalTwist ρ i) :=
  isTwist_formCap (by simp [det_neg, skewForm, det_fin_two])

/-- The matrix of a letter. -/
def letterMatrix (ρ : Fin g → Matrix.SpecialLinearGroup (Fin 2) K) :
    HandleLetter g → Matrix (Fin 2) (Fin 2) K
  | .upper i true => ρ i
  | .upper i false => (ρ i)⁻¹.1
  | .lower _ _ => 1

theorem petalTwist_mul_shift_cup (i : Fin g) :
    petalTwist ρ i * (classicalStrands K).shift (classicalStrands K).cup =
      leadingOperator (strandMatrix (Fin 1) (letterMatrix ρ (.upper i true))) := by
  refine LinearMap.ext fun φ => funext fun s => ?_
  simp only [Module.End.mul_apply, petalTwist, formCap_apply, classicalStrands_shift_apply,
    classicalStrands_cup_apply, leadingOperator_apply, letterMatrix]
  rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
  have h : ∀ x y : Fin 2, prependLetters (leadingLetters 1 (prependLetters ![x, y] s))
      (trailingLetters 2 (trailingLetters 1 (prependLetters ![x, y] s))) =
        prependLetters (uniqueElim x : Fin 1 → Fin 2) (trailingLetters 1 s) := fun x y =>
    funext fun i => by rcases i with - | i <;>
      simp [trailingLetters, prependLetters, leadingLetters, uniqueElim_const, add_comm 1,
        add_comm 2]
  have h0 : ∀ x y : Fin 2, trailingLetters 1 (prependLetters ![x, y] s) 0 = y := fun _ _ => rfl
  have h1 : ∀ x y : Fin 2, trailingLetters 1 (prependLetters ![x, y] s) 1 = s 0 := fun _ _ => rfl
  simp only [h, h0, h1, Equiv.funUnique_symm_apply]
  refine sum_congr rfl fun x _ => ?_
  simp only [← mul_assoc, ← sum_mul]
  congr 1
  simp only [strandMatrix, transpose_apply, tensorPowerMatrix, Finset.univ_unique, prod_singleton,
    uniqueElim_const, leadingLetters, Fin.default_eq_zero, Fin.val_zero]
  generalize s 0 = z
  fin_cases x <;> fin_cases z <;> simp [skewForm, mul_apply, Fin.sum_univ_two]

theorem shift_petalTwist_mul_cup (i : Fin g) :
    (classicalStrands K).shift (petalTwist ρ i) * (classicalStrands K).cup =
      leadingOperator (strandMatrix (Fin 1) (letterMatrix ρ (.upper i false))) := by
  refine LinearMap.ext fun φ => funext fun s => ?_
  simp only [Module.End.mul_apply, petalTwist, formCap_apply, classicalStrands_shift_apply,
    classicalStrands_cup_apply, leadingOperator_apply, letterMatrix]
  rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, sum_comm]
  have h : ∀ x y : Fin 2, trailingLetters 2 (prependLetters (leadingLetters 1 s)
      (prependLetters ![x, y] (trailingLetters 1 s))) =
        prependLetters (uniqueElim y : Fin 1 → Fin 2) (trailingLetters 1 s) := fun x y =>
    funext fun i => by rcases i with - | i <;>
      simp [trailingLetters, prependLetters, uniqueElim_const, add_comm 1,
        add_comm 2]
  have h0 : ∀ x y : Fin 2, prependLetters (leadingLetters 1 s)
      (prependLetters ![x, y] (trailingLetters 1 s)) 0 = s 0 := fun _ _ => rfl
  have h1 : ∀ x y : Fin 2, prependLetters (leadingLetters 1 s)
      (prependLetters ![x, y] (trailingLetters 1 s)) 1 = x := fun _ _ => rfl
  simp only [h, h0, h1, Equiv.funUnique_symm_apply]
  refine sum_congr rfl fun y _ => ?_
  simp only [← mul_assoc, ← sum_mul]
  congr 1
  simp only [strandMatrix, transpose_apply, tensorPowerMatrix, Finset.univ_unique, prod_singleton,
    uniqueElim_const, leadingLetters, Fin.default_eq_zero, Fin.val_zero,
    Matrix.SpecialLinearGroup.coe_inv]
  generalize s 0 = z
  fin_cases y <;> fin_cases z <;>
    simp [skewForm, mul_apply, Fin.sum_univ_two, adjugate_fin_two]

theorem isBlockNatural_twistedArcs (i : Fin g) : ∀ x : ℕ,
    IsBlockNatural (2 * x) 0 ((classicalStrands K).twistedArcs (petalTwist ρ i) x)
  | 0 => isBlockNatural_one 0
  | x + 1 => by
    have h : IsBlockNatural 2 0 (petalTwist ρ i) := isBlockNatural_leadingOperator _
    have h' := (h.sh x).stable x
    rw [show x + 2 + x = 2 * (x + 1) by omega, show x + 0 + x = 2 * x by omega] at h'
    exact (isBlockNatural_twistedArcs i x).mul h'

/-- The petals in front of an exchanged block are shifted behind it. -/
theorem isBlockNatural_petalClosure (a : Fin g → ℕ) : ∀ {n : ℕ}, n ≤ g →
    IsBlockNatural (rowOffset a n) 0 ((classicalStrands K).petalClosure (petalTwist ρ) a n)
  | 0, _ => by simpa using isBlockNatural_one 0
  | n + 1, h => by
    rw [petalClosure_succ _ _ _ h, rowOffset_succ a h]
    exact (isBlockNatural_petalClosure a (by omega)).mul ((isBlockNatural_twistedArcs ρ _ _).sh _)

/-- Reading the block of `j` letters in front. -/
def readBlock (j : ℕ) : StrandOperator K →ₗ[ℂ] ((Fin j → Fin 2) → K) where
  toFun x o := x 1 (prependLetters o fun _ => 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem readBlock_leadingOperator_mul (f : Matrix (Fin 2) (Fin 2) K) (j : ℕ)
    (y : StrandOperator K) : readBlock j (leadingOperator (strandMatrix (Fin j) f) * y) =
      tensorPowerMatrix (Fin j) f *ᵥ readBlock j y := by
  funext o
  simp [readBlock, leadingOperator_apply, strandMatrix, mulVec, dotProduct]

/-- The petal model of matrices of determinant one, with values in the tensors of degree `j`. -/
def classicalPetalModel (j : ℕ) :
    (classicalStrands K).PetalModel j g ((Fin j → Fin 2) → K) :=
  IsTwist.petalModel (isTwist_petalTwist ρ) j (readBlock j)

theorem classicalPetalModel_v (a : Fin g → ℕ) (x : StrandOperator K) :
    (classicalPetalModel ρ j).v a x =
      readBlock j ((classicalStrands K).sh j
        ((classicalStrands K).petalClosure (petalTwist ρ) a g) * x) :=
  rfl

/-- A closed row turns a letter into its matrix on the block. -/
private theorem sh_petalClosure_mul_blockMove (i : Fin g) (pos : Bool)
    (a : Fin g → ℕ) : ∀ {n : ℕ}, (i : ℕ) < n → n ≤ g →
    (classicalStrands K).sh j ((classicalStrands K).petalClosure (petalTwist ρ)
        ((HandleLetter.upper i pos).colours j a) n) *
      (classicalStrands K).letterMove (-1) j a (.upper i pos) =
      leadingOperator (strandMatrix (Fin j) (letterMatrix ρ (.upper i pos))) *
        (classicalStrands K).sh j ((classicalStrands K).petalClosure (petalTwist ρ) a n)
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, h, hn => by
    set p := rowOffset a i with hp
    set a' := Function.update a i (a i + j)
    have ha' : (HandleLetter.upper i pos).colours j a = a' := rfl
    rw [ha']
    have hp2 : Even p := ⟨∑ m ∈ univ.filter fun m : Fin g => (m : ℕ) < i, a m, by
      rw [hp, rowOffset, ← two_mul, mul_sum]⟩
    have hsgn : ((-1 : ℂ) ^ (j * p)) = 1 ∧ ((-1 : ℂ) ^ (j * (p + 2 * a i))) = 1 ∧
        ((-1 : ℂ) ^ (j * (p + 2 * a i + 2 * j))) = 1 :=
      ⟨(hp2.mul_left j).neg_one_pow, ((hp2.add (even_two_mul _)).mul_left j).neg_one_pow,
        (((hp2.add (even_two_mul _)).add (even_two_mul _)).mul_left j).neg_one_pow⟩
    have hinv : (-1 : ℂˣ)⁻¹ = -1 := inv_neg_one
    have hpre : (classicalStrands K).petalClosure (petalTwist ρ) a' i =
        (classicalStrands K).petalClosure (petalTwist ρ) a i :=
      (classicalStrands K).petalClosure_congr (petalTwist ρ) fun m hm =>
        Function.update_of_ne (fun e => by rw [e] at hm; omega) _ _
    have hC := (isTwist_petalTwist ρ i).isHom
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 h) with e | e
    · subst e
      rw [petalClosure_succ _ _ a' hn, petalClosure_succ _ _ a hn,
        rowOffset_update_of_le a i _ le_rfl, hpre, ← hp,
        show a' ⟨i, hn⟩ = a i + j from Function.update_self _ _ _,
        show (⟨i, hn⟩ : Fin g) = i from rfl]
      set E := (classicalStrands K).petalClosure (petalTwist ρ) a i
      have hE : IsBlockNatural p 0 E := isBlockNatural_petalClosure ρ a i.isLt.le
      have hG : ∀ f, (classicalStrands K).IsHom j j
          (leadingOperator (strandMatrix (Fin j) f) : StrandOperator K) :=
        fun f => isHom_leadingOperator _
      cases pos
      · have key : (classicalStrands K).sh j
              ((classicalStrands K).twistedArcs (petalTwist ρ i) (a i + j)) *
                (classicalStrands K).arcCup j =
            (classicalStrands K).twistedArcs (petalTwist ρ i) (a i) *
              (classicalStrands K).sh (2 * a i) (leadingOperator (strandMatrix (Fin j)
                (letterMatrix ρ (.upper i false)))) := by
          rw [add_comm (a i) j, twistedArcs_add, map_mul,
            (classicalStrands K).sh_sh (show j + j = 2 * j by omega), mul_assoc,
            ← isHom_arcCup (classicalStrands K) j, sh_zero, ← mul_assoc,
            sh_twistedArcs_mul_arcCup hC, shift_petalTwist_mul_cup, twistPower_strandMatrix,
            isHom_twistedArcs (classicalStrands K) hC (a i), sh_zero]
        simp only [letterMove, hinv, blockBack_neg_one, blockOver_neg_one, ← hp, hsgn, one_smul,
          sh_zero]
        have hE1 : IsBlockNatural (p + 2 * a i) 0 (E *
            (classicalStrands K).sh p ((classicalStrands K).twistedArcs (petalTwist ρ i) (a i))) :=
          hE.mul ((isBlockNatural_twistedArcs ρ i _).sh p)
        rw [map_mul, (classicalStrands K).sh_sh (show j + p = j + p from rfl), mul_assoc,
          ← mul_assoc ((classicalStrands K).sh (j + p) _),
          ← mul_assoc ((classicalStrands K).sh (j + p) _),
          ← isHom_blockSwap j p ((classicalStrands K).twistedArcs (petalTwist ρ i) (a i + j)),
          mul_assoc, mul_assoc, ← mul_assoc ((classicalStrands K).sh j E), hE.sh_mul_blockSwap,
          ← mul_assoc ((classicalStrands K).sh (j + p) _),
          ← (classicalStrands K).sh_sh (add_comm p j), ← map_mul, key, map_mul,
          (classicalStrands K).sh_sh (rfl : p + 2 * a i = _), blockSwap_zero_right, one_mul,
          mul_assoc ((classicalStrands K).sh p _), sh_leadingOperator_mul_blockSwap, ← mul_assoc,
          ← mul_assoc, hE1.mul_blockSwap, blockSwap_zero_left, one_mul, hG]
      · have key : (classicalStrands K).twistedArcs (petalTwist ρ i) (a i + j) *
              (classicalStrands K).sh (j + 2 * a i) ((classicalStrands K).arcCup j) =
            leadingOperator (strandMatrix (Fin j) (letterMatrix ρ (.upper i true))) *
              (classicalStrands K).sh j
                ((classicalStrands K).twistedArcs (petalTwist ρ i) (a i)) := by
          rw [add_comm (a i) j, twistedArcs_add, mul_assoc, ← (classicalStrands K).sh_sh rfl,
            ← map_mul, isHom_twistedArcs (classicalStrands K) hC (a i), sh_zero, map_mul,
            ← mul_assoc, twistedArcs_mul_sh_arcCup hC, petalTwist_mul_shift_cup,
            twistPower_strandMatrix]
        simp only [letterMove, hinv, blockBack_neg_one, blockOver_neg_one, ← hp, hsgn, one_smul,
          sh_zero]
        have hE' : IsBlockNatural (p + 2 * (a i + j)) 0 (E * (classicalStrands K).sh p
            ((classicalStrands K).twistedArcs (petalTwist ρ i) (a i + j))) :=
          hE.mul ((isBlockNatural_twistedArcs ρ i _).sh p)
        rw [show p + 2 * a i + 2 * j = p + 2 * (a i + j) by omega, ← mul_assoc, ← mul_assoc,
          hE'.sh_mul_blockSwap, blockSwap_zero_right, one_mul, mul_assoc E, add_assoc p j,
          ← (classicalStrands K).sh_sh (rfl : p + (j + 2 * a i) = _), ← map_mul, key, map_mul,
          (classicalStrands K).sh_sh (rfl : p + j = _), ← mul_assoc E,
          mul_assoc (E * _), ← isHom_blockSwap p j, ← mul_assoc, mul_assoc E,
          sh_leadingOperator_mul_blockSwap, ← mul_assoc, hE.mul_blockSwap, blockSwap_zero_left,
          one_mul, ← hG, map_mul, (classicalStrands K).sh_sh (add_comm j p), mul_assoc]
    · have hL : (classicalStrands K).IsHom (j + rowOffset a n) (j + rowOffset a' n)
          ((classicalStrands K).letterMove (-1) j a (.upper i pos)) := by
        have hoff : rowOffset a' n + 2 * a i = rowOffset a n + 2 * (a i + j) :=
          rowOffset_update_of_lt a i (a i + j) e
        have hle : p + 2 * a i ≤ rowOffset a n := by
          rw [hp, ← rowOffset_succ a i.isLt]
          exact Finset.sum_le_sum_of_subset fun m hm => by simp at hm ⊢; omega
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
        cases pos <;> simp only [letterMove, hinv, blockBack_neg_one, blockOver_neg_one, ← hp,
          hsgn, one_smul, sh_zero]
        · have h₁ := (isHom_blockSwap (K := K) (p + 2 * a i) j).stable r
          have h₂ := ((isHom_arcCup (classicalStrands K) j).sh p).stable (2 * a i + j + r)
          have h₃ := (isHom_blockSwap (K := K) j p).stable (2 * a i + 2 * j + r)
          rw [show p + 2 * a i + j + r = j + rowOffset a n by omega] at h₁
          rw [show p + 0 + (2 * a i + j + r) = j + rowOffset a n by omega,
            show p + 2 * j + (2 * a i + j + r) = j + rowOffset a' n by omega] at h₂
          rw [show j + p + (2 * a i + 2 * j + r) = j + rowOffset a' n by omega] at h₃
          exact (h₃.mul h₂).mul h₁
        · have h₁ := (isHom_blockSwap (K := K) p j).stable (2 * a i + r)
          have h₂ := ((isHom_arcCup (classicalStrands K) j).sh (p + j + 2 * a i)).stable r
          have h₃ := (isHom_blockSwap (K := K) j (p + 2 * a i + 2 * j)).stable r
          rw [show p + j + (2 * a i + r) = j + rowOffset a n by omega] at h₁
          rw [show p + j + 2 * a i + 0 + r = j + rowOffset a n by omega,
            show p + j + 2 * a i + 2 * j + r = j + rowOffset a' n by omega] at h₂
          rw [show j + (p + 2 * a i + 2 * j) + r = j + rowOffset a' n by omega] at h₃
          exact (h₃.mul h₂).mul h₁
      rw [petalClosure_succ _ _ a' hn, petalClosure_succ _ _ a hn,
        show a' ⟨n, hn⟩ = a ⟨n, hn⟩ from
          Function.update_of_ne (fun e' => by simp [← e'] at e) _ _,
        map_mul, (classicalStrands K).sh_sh rfl, mul_assoc, ← hL, ← mul_assoc, ← ha',
        sh_petalClosure_mul_blockMove i pos a e (by omega), map_mul,
        (classicalStrands K).sh_sh rfl, mul_assoc]

/-- A closed row of all petals turns a letter into its matrix on the block. -/
theorem sh_petalClosure_mul_letterMove (ℓ : HandleLetter g) (a : Fin g → ℕ) :
    (classicalStrands K).sh j
        ((classicalStrands K).petalClosure (petalTwist ρ) (ℓ.colours j a) g) *
      (classicalStrands K).letterMove (-1) j a ℓ =
      leadingOperator (strandMatrix (Fin j) (letterMatrix ρ ℓ)) *
        (classicalStrands K).sh j ((classicalStrands K).petalClosure (petalTwist ρ) a g) := by
  rcases ℓ with ⟨i, pos⟩ | ⟨t, pos⟩
  · exact sh_petalClosure_mul_blockMove ρ i pos a i.isLt le_rfl
  · have h1 : strandMatrix (Fin j) (1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
      rw [strandMatrix, tensorPowerMatrix_one, transpose_one]
    cases pos <;>
      simp [letterMove, letterMatrix, HandleLetter.colours, blockBack_neg_one, blockOver_neg_one,
        h1, blockSwap_mul_blockSwap, smul_smul, ← pow_add, ← two_mul]

/-- Carrying the block along a letter acts by its matrix on every factor. -/
theorem classicalPetalModel_letterMove (ℓ : HandleLetter g) (a : Fin g → ℕ)
    (x : StrandOperator K) :
    (classicalPetalModel ρ j).v (ℓ.colours j a)
        ((classicalStrands K).letterMove (-1) j a ℓ * x) =
      tensorPowerMatrix (Fin j) (letterMatrix ρ ℓ) *ᵥ (classicalPetalModel ρ j).v a x := by
  rw [classicalPetalModel_v, classicalPetalModel_v, ← readBlock_leadingOperator_mul, ← mul_assoc,
    sh_petalClosure_mul_letterMove, mul_assoc]

end Canon

end
