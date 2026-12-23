import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StrandCrossing
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StrandMap
import Canon.Other.Proofs.Lemmas.LinearAlgebra.AxisPairing
import Mathlib.Analysis.Complex.Basic

/-!
# Strands at `A = -1`

The invariant alternating form of `SL(2)` makes the functions of sequences of two letters an algebra
with a shift with loop value `-2`. At `A = -1` a crossing is then minus the exchange of two letters,
so a braiding of blocks exchanges blocks of letters and is natural for every matrix.

## Main definitions

* `Canon.classicalStrands`: the algebra with a shift;
* `Canon.blockSwap`: the exchange of two blocks of letters;
* `Canon.IsBlockNatural`: a closing of strands that commutes with the exchanges.
-/

noncomputable section

namespace Canon

open Finset Matrix

namespace StrandShift

/-- An algebra with a shift over an extension of the scalars, read over the scalars. -/
def restrictScalars {K L : Type*} [CommRing K] [CommRing L] [Algebra K L] {δ : K} {δ' : L}
    {A : Type*} [Ring A] [Algebra L A] [Algebra K A] [IsScalarTower K L A]
    (S : StrandShift δ' A) (h : algebraMap K L δ = δ') : StrandShift δ A where
  shift := S.shift.restrictScalars K
  cup := S.cup
  cap := S.cap
  cap_mul_cup := by rw [S.cap_mul_cup, ← h, algebraMap_smul]
  cap_mul_shift_cup := S.cap_mul_shift_cup
  shift_cap_mul_cup := S.shift_cap_mul_cup
  shift_shift_mul_cup := S.shift_shift_mul_cup
  cap_mul_shift_shift := S.cap_mul_shift_shift

theorem sh_restrictScalars {K L : Type*} [CommRing K] [CommRing L] [Algebra K L] {δ : K} {δ' : L}
    {A : Type*} [Ring A] [Algebra L A] [Algebra K A] [IsScalarTower K L A]
    (S : StrandShift δ' A) (h : algebraMap K L δ = δ') (n : ℕ) (f : A) :
    (S.restrictScalars h).sh n f = S.sh n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => exact ih _

end StrandShift

variable (K : Type*) [CommRing K] [Algebra ℂ K]

omit [Algebra ℂ K] in
/-- The two forms of the strands at loop value `-2`. -/
theorem isSnakePair_skewForm :
    PlanarMatching.IsSnakePair (fun x y : Fin 2 => (skewForm : Matrix (Fin 2) (Fin 2) K) x y)
      fun x y => -skewForm x y where
  top x y := by fin_cases x <;> fin_cases y <;> simp [skewForm]
  bottom x y := by fin_cases x <;> fin_cases y <;> simp [skewForm]

/-- The operators on functions of sequences of two letters. -/
abbrev StrandOperator : Type _ := Module.End K ((ℕ → Fin 2) → K)

/-- The strands at `A = -1` over the complex numbers. -/
def classicalStrands : StrandShift (-2 : ℂ) (StrandOperator K) :=
  (isSnakePair_skewForm K).strandShift.restrictScalars (by
    simp [PlanarMatching.loopValue, Fin.sum_univ_two, skewForm, map_ofNat]
    norm_num)

variable {K}

theorem classicalStrands_sh (n : ℕ) (f : StrandOperator K) :
    (classicalStrands K).sh n f = (isSnakePair_skewForm K).strandShift.sh n f :=
  StrandShift.sh_restrictScalars _ _ n f

theorem classicalStrands_sh_apply (n : ℕ) (f : StrandOperator K) (φ : (ℕ → Fin 2) → K)
    (s : ℕ → Fin 2) : (classicalStrands K).sh n f φ s =
      f (fun t => φ (prependLetters (leadingLetters n s) t)) (trailingLetters n s) := by
  rw [classicalStrands_sh]
  exact (isSnakePair_skewForm K).strandShift_sh_apply n f φ s

/-- A matrix on the first letters commutes past shifted operators. -/
theorem isHom_leadingOperator {n m : ℕ} (M : Matrix (Fin n → Fin 2) (Fin m → Fin 2) K) :
    (classicalStrands K).IsHom n m (leadingOperator M) := fun g => by
  rw [classicalStrands_sh, classicalStrands_sh]
  exact (isSnakePair_skewForm K).isHom_leadingOperator M g

/-! ### Exchanges of blocks of letters -/

/-- A sequence with its first `p` letters moved behind the next `q`. -/
def swapBlocks (p q : ℕ) (s : ℕ → Fin 2) : ℕ → Fin 2 :=
  fun i => if i < q then s (p + i) else if i < p + q then s (i - q) else s i

variable (K) in
/-- The exchange of the first `p` letters with the next `q`. -/
def blockSwap (p q : ℕ) : StrandOperator K :=
  LinearMap.funLeft K K (swapBlocks p q)

omit [Algebra ℂ K] in
theorem blockSwap_apply (p q : ℕ) (φ : (ℕ → Fin 2) → K) (s : ℕ → Fin 2) :
    blockSwap K p q φ s = φ (swapBlocks p q s) :=
  rfl

omit [Algebra ℂ K] in
@[simp] theorem blockSwap_zero_left (q : ℕ) : blockSwap K 0 q = 1 := by
  refine LinearMap.ext fun φ => funext fun s => congrArg φ (funext fun i => ?_)
  simp only [swapBlocks]
  split_ifs <;> first | rfl | (congr 1; omega)

omit [Algebra ℂ K] in
@[simp] theorem blockSwap_zero_right (p : ℕ) : blockSwap K p 0 = 1 := by
  refine LinearMap.ext fun φ => funext fun s => congrArg φ (funext fun i => ?_)
  simp [swapBlocks]

omit [Algebra ℂ K] in
theorem blockSwap_mul_blockSwap (p q : ℕ) : blockSwap K p q * blockSwap K q p = 1 := by
  refine LinearMap.ext fun φ => funext fun s => congrArg φ (funext fun i => ?_)
  simp only [swapBlocks]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)

theorem sh_blockSwap_mul_blockSwap (n p j : ℕ) :
    (classicalStrands K).sh n (blockSwap K p j) * blockSwap K n j = blockSwap K (n + p) j := by
  refine LinearMap.ext fun φ => funext fun s => ?_
  simp only [Module.End.mul_apply, classicalStrands_sh_apply, blockSwap_apply]
  refine congrArg φ (funext fun i => ?_)
  simp only [swapBlocks, prependLetters, leadingLetters, trailingLetters]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)

theorem blockSwap_mul_sh_blockSwap (j n p : ℕ) :
    blockSwap K j n * (classicalStrands K).sh n (blockSwap K j p) = blockSwap K j (n + p) := by
  refine LinearMap.ext fun φ => funext fun s => ?_
  simp only [Module.End.mul_apply, classicalStrands_sh_apply, blockSwap_apply]
  refine congrArg φ (funext fun i => ?_)
  simp only [swapBlocks, prependLetters, leadingLetters, trailingLetters]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)

theorem isHom_blockSwap (p q : ℕ) :
    (classicalStrands K).IsHom (p + q) (p + q) (blockSwap K p q) := fun g => by
  refine LinearMap.ext fun φ => funext fun s => ?_
  simp only [Module.End.mul_apply, classicalStrands_sh_apply, blockSwap_apply]
  have htr : trailingLetters (p + q) (swapBlocks p q s) = trailingLetters (p + q) s := by
    funext i
    simp only [swapBlocks, trailingLetters]
    rw [if_neg (by omega), if_neg (by omega)]
  rw [htr]
  refine congrArg (fun ψ => g ψ _) (funext fun t => ?_)
  refine congrArg φ (funext fun i => ?_)
  simp only [swapBlocks, prependLetters, leadingLetters]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- A matrix on the letters behind a block, pulled in front of it. -/
theorem sh_leadingOperator_mul_blockSwap {n m : ℕ} (j : ℕ)
    (M : Matrix (Fin n → Fin 2) (Fin m → Fin 2) K) :
    (classicalStrands K).sh j (leadingOperator M) * blockSwap K j n =
      blockSwap K j m * leadingOperator M := by
  refine LinearMap.ext fun φ => funext fun s => ?_
  simp only [Module.End.mul_apply, classicalStrands_sh_apply, blockSwap_apply,
    leadingOperator_apply]
  refine sum_congr rfl fun a _ => congrArg₂ (· * ·) (congrArg _ (funext fun i => ?_))
    (congrArg φ (funext fun i => ?_))
  · simp [swapBlocks, leadingLetters, trailingLetters]
  · simp only [swapBlocks, prependLetters, leadingLetters, trailingLetters]
    split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp) | (congr 1; omega)

/-- A matrix on the letters in front of a block, pushed behind it. -/
theorem leadingOperator_mul_blockSwap {n m : ℕ} (j : ℕ)
    (M : Matrix (Fin n → Fin 2) (Fin m → Fin 2) K) :
    leadingOperator M * blockSwap K n j =
      blockSwap K m j * (classicalStrands K).sh j (leadingOperator M) := by
  refine LinearMap.ext fun φ => funext fun s => ?_
  simp only [Module.End.mul_apply, classicalStrands_sh_apply, blockSwap_apply,
    leadingOperator_apply]
  refine sum_congr rfl fun a _ => congrArg₂ (· * ·) (congrArg _ (funext fun i => ?_))
    (congrArg φ (funext fun i => ?_))
  · simp [swapBlocks, leadingLetters, trailingLetters]
    intro h
    omega
  · simp only [swapBlocks, prependLetters, leadingLetters, trailingLetters]
    split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)

/-- One and the turn-back exchange two letters. -/
theorem one_add_cup_mul_cap :
    1 + (classicalStrands K).cup * (classicalStrands K).cap = blockSwap K 1 1 := by
  refine LinearMap.ext fun φ => funext fun s => ?_
  show φ s + (isSnakePair_skewForm K).strandShift.cup
    ((isSnakePair_skewForm K).strandShift.cap φ) s = _
  rw [show (isSnakePair_skewForm K).strandShift.cup = leadingOperator _ from rfl,
    PlanarMatching.IsSnakePair.leadingOperator_cup_apply,
    show (isSnakePair_skewForm K).strandShift.cap = leadingOperator _ from rfl,
    PlanarMatching.IsSnakePair.leadingOperator_cap_apply, blockSwap_apply]
  have hs : φ s = φ (prependLetters ![s 0, s 1] (trailingLetters 2 s)) := by
    refine congrArg φ (funext fun i => ?_)
    rcases i with - | - | i <;> simp [prependLetters, trailingLetters, add_comm 2]
  have hw : swapBlocks 1 1 s = prependLetters ![s 1, s 0] (trailingLetters 2 s) := by
    funext i
    rcases i with - | - | i <;> simp [prependLetters, trailingLetters, swapBlocks, add_comm 2]
  rw [hs, hw]
  generalize s 0 = x
  generalize s 1 = y
  fin_cases x <;> fin_cases y <;> simp [Fin.sum_univ_two, skewForm]

/-- A crossing at `A = -1` is minus an exchange. -/
theorem crossing_neg_one (k : ℕ) :
    (classicalStrands K).crossing (-1) k =
      (-1 : ℂ) • (classicalStrands K).sh k (blockSwap K 1 1) := by
  rw [← one_add_cup_mul_cap, map_add, map_one, StrandShift.crossing, smul_add]
  simp

theorem strandOver_neg_one (k n : ℕ) : (classicalStrands K).strandOver (-1) k n =
    (-1 : ℂ) ^ n • (classicalStrands K).sh k (blockSwap K n 1) := by
  induction n with
  | zero => simp [StrandShift.strandOver]
  | succ n ih =>
    rw [StrandShift.strandOver, ih, crossing_neg_one, smul_mul_smul_comm, ← pow_succ',
      ← (classicalStrands K).sh_sh rfl, ← map_mul, sh_blockSwap_mul_blockSwap]

/-- A block moved right at `A = -1` exchanges two blocks. -/
theorem blockOver_neg_one (k m n : ℕ) : (classicalStrands K).blockOver (-1) k m n =
    (-1 : ℂ) ^ (m * n) • (classicalStrands K).sh k (blockSwap K n m) := by
  induction m with
  | zero => simp [StrandShift.blockOver]
  | succ m ih =>
    rw [StrandShift.blockOver, ih, strandOver_neg_one, smul_mul_smul_comm, ← pow_add,
      ← (classicalStrands K).sh_sh rfl, ← map_mul, blockSwap_mul_sh_blockSwap, Nat.succ_mul]

theorem strandBack_neg_one (k n : ℕ) : (classicalStrands K).strandBack (-1) k n =
    (-1 : ℂ) ^ n • (classicalStrands K).sh k (blockSwap K 1 n) := by
  induction n with
  | zero => simp [StrandShift.strandBack]
  | succ n ih =>
    rw [StrandShift.strandBack, ih, crossing_neg_one, smul_mul_smul_comm, ← pow_succ,
      ← (classicalStrands K).sh_sh rfl, ← map_mul, blockSwap_mul_sh_blockSwap]

/-- A block moved left at `A = -1` exchanges two blocks. -/
theorem blockBack_neg_one (k m n : ℕ) : (classicalStrands K).blockBack (-1) k m n =
    (-1 : ℂ) ^ (m * n) • (classicalStrands K).sh k (blockSwap K m n) := by
  induction m generalizing k with
  | zero => simp [StrandShift.blockBack]
  | succ m ih =>
    rw [StrandShift.blockBack, ih, strandBack_neg_one, smul_mul_smul_comm, ← pow_add,
      ← (classicalStrands K).sh_sh rfl, ← map_mul, sh_blockSwap_mul_blockSwap, Nat.succ_mul,
      add_comm 1 m]

/-- An element from `n` strands to `m` commutes with the exchanges. -/
structure IsBlockNatural (n m : ℕ) (X : StrandOperator K) : Prop where
  /-- It goes from `n` strands to `m`. -/
  isHom : (classicalStrands K).IsHom n m X
  /-- It passes an exchange with a block in front. -/
  sh_mul_blockSwap : ∀ j,
    (classicalStrands K).sh j X * blockSwap K j n = blockSwap K j m * X
  /-- It passes an exchange with a block behind. -/
  mul_blockSwap : ∀ j,
    X * blockSwap K n j = blockSwap K m j * (classicalStrands K).sh j X

theorem isBlockNatural_one (n : ℕ) : IsBlockNatural n n (1 : StrandOperator K) where
  isHom := .one
  sh_mul_blockSwap j := by simp
  mul_blockSwap j := by simp

theorem isBlockNatural_leadingOperator {n m : ℕ}
    (M : Matrix (Fin n → Fin 2) (Fin m → Fin 2) K) :
    IsBlockNatural n m (leadingOperator M) where
  isHom := isHom_leadingOperator M
  sh_mul_blockSwap j := sh_leadingOperator_mul_blockSwap j M
  mul_blockSwap j := leadingOperator_mul_blockSwap j M

namespace IsBlockNatural

variable {n m k : ℕ} {X Y : StrandOperator K}

/-- Composites of natural elements are natural. -/
theorem mul (hX : IsBlockNatural m k X) (hY : IsBlockNatural n m Y) :
    IsBlockNatural n k (X * Y) where
  isHom := hX.isHom.mul hY.isHom
  sh_mul_blockSwap j := by
    rw [map_mul, mul_assoc, hY.sh_mul_blockSwap, ← mul_assoc, hX.sh_mul_blockSwap, mul_assoc]
  mul_blockSwap j := by
    rw [mul_assoc, hY.mul_blockSwap, ← mul_assoc, hX.mul_blockSwap, map_mul, mul_assoc]

/-- Strands on the left keep naturality. -/
theorem sh (hX : IsBlockNatural n m X) (i : ℕ) :
    IsBlockNatural (i + n) (i + m) ((classicalStrands K).sh i X) where
  isHom := hX.isHom.sh i
  sh_mul_blockSwap j := by
    rw [← blockSwap_mul_sh_blockSwap, ← blockSwap_mul_sh_blockSwap,
      StrandShift.sh_sh (i := j) (j := i) (S := classicalStrands K) rfl, ← mul_assoc,
      ← isHom_blockSwap j i X, mul_assoc,
      ← StrandShift.sh_sh (S := classicalStrands K) (add_comm i j), ← map_mul,
      hX.sh_mul_blockSwap, map_mul, ← mul_assoc]
  mul_blockSwap j := by
    rw [← sh_blockSwap_mul_blockSwap, ← sh_blockSwap_mul_blockSwap, ← mul_assoc, ← map_mul,
      hX.mul_blockSwap, map_mul, StrandShift.sh_sh (i := i) (j := j) (S := classicalStrands K) rfl,
      mul_assoc, ← isHom_blockSwap i j X, ← mul_assoc,
      StrandShift.sh_sh (S := classicalStrands K) (add_comm j i)]

/-- Strands on the right keep naturality. -/
theorem stable (hX : IsBlockNatural n m X) (r : ℕ) : IsBlockNatural (n + r) (m + r) X where
  isHom := hX.isHom.stable r
  sh_mul_blockSwap j := by
    rw [← blockSwap_mul_sh_blockSwap, ← mul_assoc, hX.sh_mul_blockSwap, mul_assoc, hX.isHom,
      ← mul_assoc, blockSwap_mul_sh_blockSwap]
  mul_blockSwap j := by
    rw [← sh_blockSwap_mul_blockSwap, ← mul_assoc, hX.isHom, mul_assoc, hX.mul_blockSwap,
      ← mul_assoc, sh_blockSwap_mul_blockSwap]

end IsBlockNatural

end Canon

end
