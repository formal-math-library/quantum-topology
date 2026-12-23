import Canon.Other.Proofs.Lemmas.DiagramAlgebra.ChebyshevQuantumInteger
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.JonesWenzlTrace
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Monoidal
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StrandShift
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.WeightTrace

/-!
# The Temperley–Lieb category in an algebra with a shift

A snake pair lets the endomorphisms of the functions of sequences of letters carry a shift, a cup
and a cap. The matrices of morphisms act on the first letters, and send composites to products and
juxtapositions to products with a shifted right factor.

## Main definitions

* `Canon.PlanarMatching.IsSnakePair.strandShift`: the shift, cup and cap of a snake pair.
* `Canon.TL.strandMap`: the operator of a morphism.

## Main results

* `Canon.TL.strandMap_tensorHom`
* `Canon.TL.strandMap_jonesWenzl`
* `Canon.TL.arcCap_mul_strandMap_mul_arcCup`
-/

noncomputable section

namespace Canon

open CategoryTheory PlanarMatching Finset

variable {n m k : ℕ} {R : Type*} [CommRing R] {L : Type*}

/-- The first `n` letters of a sequence. -/
def leadingLetters (n : ℕ) (s : ℕ → L) : Fin n → L := fun i => s i

/-- A sequence without its first `n` letters. -/
def trailingLetters (n : ℕ) (s : ℕ → L) : ℕ → L := fun i => s (n + i)

/-- A word put in front of a sequence. -/
def prependLetters (a : Fin n → L) (s : ℕ → L) : ℕ → L :=
  fun i => if h : i < n then a ⟨i, h⟩ else s (i - n)

/-- The first letters after prepending are the word. -/
@[simp] theorem leadingLetters_prependLetters (a : Fin n → L) (s : ℕ → L) :
    leadingLetters n (prependLetters a s) = a :=
  funext fun i => dif_pos i.isLt

/-- The later letters after prepending are the sequence. -/
@[simp] theorem trailingLetters_prependLetters (a : Fin n → L) (s : ℕ → L) :
    trailingLetters n (prependLetters a s) = s :=
  funext fun i => by simp [trailingLetters, prependLetters]

/-- A sequence is its first letters in front of the later ones. -/
@[simp] theorem prependLetters_leading_trailing (n : ℕ) (s : ℕ → L) :
    prependLetters (leadingLetters n s) (trailingLetters n s) = s := by
  funext i
  by_cases h : i < n
  · simp [prependLetters, leadingLetters, h]
  · simp [prependLetters, trailingLetters, h, show n + (i - n) = i by omega]

/-- The first letters, cut in two. -/
theorem leadingLetters_add (n m : ℕ) (s : ℕ → L) :
    leadingLetters (n + m) s =
      Fin.append (leadingLetters n s) (leadingLetters m (trailingLetters n s)) := by
  funext i
  induction i using Fin.addCases <;> simp [leadingLetters, trailingLetters]

/-- Dropping letters in two steps. -/
theorem trailingLetters_add (n m : ℕ) (s : ℕ → L) :
    trailingLetters (n + m) s = trailingLetters m (trailingLetters n s) :=
  funext fun i => congrArg s (add_assoc n m i)

/-- Prepending two words one after the other. -/
theorem prependLetters_append (a : Fin n → L) (b : Fin m → L) (s : ℕ → L) :
    prependLetters (Fin.append a b) s = prependLetters a (prependLetters b s) := by
  funext i
  simp only [prependLetters]
  by_cases h : i < n
  · rw [dif_pos h, dif_pos (by omega)]
    exact Fin.append_left a b ⟨i, h⟩
  · by_cases h' : i < n + m
    · rw [dif_neg h, dif_pos h', dif_pos (show i - n < m by omega)]
      rw [show (⟨i, h'⟩ : Fin (n + m)) = Fin.natAdd n ⟨i - n, by omega⟩ from
        Fin.ext (by simp; omega)]
      exact Fin.append_right a b _
    · rw [dif_neg h, dif_neg h', dif_neg (show ¬i - n < m by omega), Nat.sub_add_eq]

/-- The empty word in front changes nothing. -/
@[simp] theorem prependLetters_zero (a : Fin 0 → L) (s : ℕ → L) : prependLetters a s = s :=
  funext fun i => by simp [prependLetters]

/-- Dropping no letters changes nothing. -/
@[simp] theorem trailingLetters_zero (s : ℕ → L) : trailingLetters 0 s = s :=
  funext fun i => congrArg s (zero_add i)

variable (R L) in
/-- An operator acting on all but the first letter. -/
def letterShift : Module.End R ((ℕ → L) → R) →ₐ[R] Module.End R ((ℕ → L) → R) :=
  AlgHom.ofLinearMap
    { toFun := fun f => LinearMap.pi fun s => LinearMap.proj (trailingLetters 1 s) ∘ₗ f ∘ₗ
        LinearMap.funLeft R R (prependLetters (leadingLetters 1 s))
      map_add' := fun f g => by ext φ s; simp
      map_smul' := fun r f => by ext φ s; simp }
    (by ext φ s; simp [LinearMap.funLeft_apply])
    (fun f g => by
      refine LinearMap.ext fun φ => funext fun s => ?_
      show f (g _) _ = f _ _
      refine congrArg (fun ψ => f ψ _) (funext fun t => ?_)
      simp [LinearMap.funLeft_apply])

/-- The shift applies an operator behind the first letter. -/
theorem letterShift_apply (f : Module.End R ((ℕ → L) → R)) (φ : (ℕ → L) → R) (s : ℕ → L) :
    letterShift R L f φ s =
      f (fun t => φ (prependLetters (leadingLetters 1 s) t)) (trailingLetters 1 s) :=
  rfl

variable [Fintype L]

/-- A matrix acting on the first letters of sequences. -/
def leadingOperator :
    Matrix (Fin n → L) (Fin m → L) R →ₗ[R] Module.End R ((ℕ → L) → R) where
  toFun M := LinearMap.pi fun s => ∑ a : Fin n → L,
    M a (leadingLetters m s) • LinearMap.proj (prependLetters a (trailingLetters m s))
  map_add' M N := by ext φ s; simp [add_mul, sum_add_distrib]
  map_smul' r M := by ext φ s; simp [mul_sum, mul_assoc]

/-- The value of a matrix acting on the first letters. -/
theorem leadingOperator_apply (M : Matrix (Fin n → L) (Fin m → L) R) (φ : (ℕ → L) → R)
    (s : ℕ → L) : leadingOperator M φ s =
      ∑ a : Fin n → L, M a (leadingLetters m s) * φ (prependLetters a (trailingLetters m s)) := by
  simp [leadingOperator]

/-- Products of matrices act in the opposite order. -/
theorem leadingOperator_mul (M : Matrix (Fin n → L) (Fin m → L) R)
    (N : Matrix (Fin m → L) (Fin k → L) R) :
    leadingOperator (M * N) = leadingOperator N * leadingOperator M := by
  refine LinearMap.ext fun φ => funext fun s => ?_
  rw [Module.End.mul_apply, leadingOperator_apply, leadingOperator_apply]
  simp only [leadingOperator_apply, leadingLetters_prependLetters, trailingLetters_prependLetters,
    Matrix.mul_apply, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

variable [DecidableEq L]

/-- The identity matrix acts as the identity. -/
@[simp] theorem leadingOperator_one :
    leadingOperator (1 : Matrix (Fin n → L) (Fin n → L) R) = 1 := by
  refine LinearMap.ext fun φ => funext fun s => ?_
  simp [leadingOperator_apply, Matrix.one_apply]

omit [Fintype L] in
/-- The matrix of one cup acting on the first letters. -/
theorem PlanarMatching.weightMatrix_nestedCup_one (c d : L → L → R) (e : Fin 0 → L)
    (t : Fin (1 + 1) → L) : weightMatrix c d (nestedCup 1) e t = c (t 0) (t 1) := by
  have h := weightMatrix_nestedCup_apply c d e (fun _ : Fin 1 => t 0) (fun _ : Fin 1 => t 1)
  have ht : Fin.append (fun _ : Fin 1 => t 0) (fun _ : Fin 1 => t 1) = t :=
    funext fun i => by fin_cases i <;> rfl
  rw [ht] at h
  simpa using h

omit [Fintype L] in
/-- The matrix of one cap acting on the first letters. -/
theorem PlanarMatching.weightMatrix_nestedCap_one (c d : L → L → R) (e : Fin 0 → L)
    (t : Fin (1 + 1) → L) : weightMatrix c d (nestedCap 1) t e = d (t 0) (t 1) := by
  rw [nestedCap, weightMatrix_reflect, Matrix.transpose_apply, weightMatrix_nestedCup_one]

omit [DecidableEq L] in
/-- A sum over words of two letters. -/
theorem sum_letters_pair {M : Type*} [AddCommMonoid M] (F : (Fin (1 + 1) → L) → M) :
    ∑ w, F w = ∑ a, ∑ b, F ![a, b] := by
  rw [← (finTwoArrowEquiv L).symm.sum_comp, Fintype.sum_prod_type]
  rfl

namespace PlanarMatching.IsSnakePair

variable {c d : L → L → R}

/-- The operator of a cup. -/
theorem leadingOperator_cup_apply (φ : (ℕ → L) → R) (s : ℕ → L) :
    leadingOperator (weightMatrix c d (nestedCup 1)) φ s =
      c (s 0) (s 1) * φ (trailingLetters 2 s) := by
  simp only [leadingOperator_apply, weightMatrix_nestedCup_one, Fintype.sum_unique,
    prependLetters_zero]
  rfl

/-- The operator of a cap. -/
theorem leadingOperator_cap_apply (φ : (ℕ → L) → R) (s : ℕ → L) :
    leadingOperator (weightMatrix c d (nestedCap 1)) φ s =
      ∑ a, ∑ b, d a b * φ (prependLetters ![a, b] s) := by
  simp only [leadingOperator_apply, weightMatrix_nestedCap_one, trailingLetters_zero,
    sum_letters_pair]
  rfl

/-- The strands of a snake pair. -/
def strandShift (h : IsSnakePair c d) :
    StrandShift (loopValue c d) (Module.End R ((ℕ → L) → R)) where
  shift := letterShift R L
  cup := leadingOperator (weightMatrix c d (nestedCup 1))
  cap := leadingOperator (weightMatrix c d (nestedCap 1))
  cap_mul_cup := by
    refine LinearMap.ext fun φ => funext fun s => ?_
    simp only [Module.End.mul_apply, leadingOperator_cap_apply, leadingOperator_cup_apply]
    have key : ∀ a b : L, trailingLetters 2 (prependLetters ![a, b] s) = s := fun a b =>
      trailingLetters_prependLetters _ s
    simp only [key]
    simp [loopValue, sum_mul, mul_assoc, mul_left_comm, prependLetters]
  cap_mul_shift_cup := by
    refine LinearMap.ext fun φ => funext fun s => ?_
    simp only [Module.End.mul_apply, leadingOperator_cap_apply, letterShift_apply,
      leadingOperator_cup_apply]
    have key : ∀ a b : L, prependLetters (leadingLetters 1 (prependLetters ![a, b] s))
        (trailingLetters 2 (trailingLetters 1 (prependLetters ![a, b] s))) =
          prependLetters ![a] (trailingLetters 1 s) := fun a b => by
      funext i
      rcases i with - | i
      · rfl
      · simp [prependLetters, trailingLetters, show 1 + (2 + i) - 2 = 1 + i by omega]
    have h0 : ∀ a b : L, trailingLetters 1 (prependLetters ![a, b] s) 0 = b := fun a b => rfl
    have h1 : ∀ a b : L, trailingLetters 1 (prependLetters ![a, b] s) 1 = s 0 := fun a b => rfl
    have hs : prependLetters ![s 0] (trailingLetters 1 s) = s := by
      conv_rhs => rw [← prependLetters_leading_trailing 1 s]
      exact congrArg (prependLetters · _) (funext fun i => by fin_cases i; rfl)
    simp only [key, h0, h1, ← mul_assoc, ← sum_mul, h.bottom]
    simp [ite_mul, hs]
  shift_cap_mul_cup := by
    refine LinearMap.ext fun φ => funext fun s => ?_
    simp only [Module.End.mul_apply, leadingOperator_cap_apply, letterShift_apply,
      leadingOperator_cup_apply]
    have key : ∀ a b : L, trailingLetters 2 (prependLetters (leadingLetters 1 s)
        (prependLetters ![a, b] (trailingLetters 1 s))) =
          prependLetters ![b] (trailingLetters 1 s) := fun a b => by
      funext i
      rcases i with - | i
      · rfl
      · simp only [prependLetters, trailingLetters]
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
        exact congrArg s (by omega)
    have h0 : ∀ a b : L, prependLetters (leadingLetters 1 s)
        (prependLetters ![a, b] (trailingLetters 1 s)) 0 = s 0 := fun a b => rfl
    have h1 : ∀ a b : L, prependLetters (leadingLetters 1 s)
        (prependLetters ![a, b] (trailingLetters 1 s)) 1 = a := fun a b => rfl
    have hs : prependLetters ![s 0] (trailingLetters 1 s) = s := by
      conv_rhs => rw [← prependLetters_leading_trailing 1 s]
      exact congrArg (prependLetters · _) (funext fun i => by fin_cases i; rfl)
    simp only [key, h0, h1]
    rw [sum_comm]
    simp only [← mul_assoc, fun a b => mul_comm (d a b) (c (s 0) a), ← sum_mul, h.top]
    simp [ite_mul, hs]
  shift_shift_mul_cup g := by
    refine LinearMap.ext fun φ => funext fun s => ?_
    simp only [Module.End.mul_apply, letterShift_apply, leadingOperator_cup_apply]
    have key : ∀ t : ℕ → L, trailingLetters 2 (prependLetters (leadingLetters 1 s)
        (prependLetters (leadingLetters 1 (trailingLetters 1 s)) t)) = t := fun t => by
      rw [← prependLetters_append, show leadingLetters 1 s = leadingLetters 1 s from rfl]
      exact trailingLetters_prependLetters _ t
    have h0 : ∀ t : ℕ → L, prependLetters (leadingLetters 1 s)
        (prependLetters (leadingLetters 1 (trailingLetters 1 s)) t) 0 = s 0 := fun t => rfl
    have h1 : ∀ t : ℕ → L, prependLetters (leadingLetters 1 s)
        (prependLetters (leadingLetters 1 (trailingLetters 1 s)) t) 1 = s 1 := fun t => rfl
    simp only [key, h0, h1]
    show g (c (s 0) (s 1) • φ) _ = _
    rw [map_smul, ← trailingLetters_add]
    rfl
  cap_mul_shift_shift g := by
    refine LinearMap.ext fun φ => funext fun s => ?_
    simp only [Module.End.mul_apply, letterShift_apply, leadingOperator_cap_apply]
    have key : ∀ a b : L, trailingLetters 1 (trailingLetters 1 (prependLetters ![a, b] s)) = s :=
      fun a b => (trailingLetters_add 1 1 _).symm.trans (trailingLetters_prependLetters _ s)
    have h1 : ∀ (a b : L) (t : ℕ → L),
        prependLetters (leadingLetters 1 (prependLetters ![a, b] s))
          (prependLetters (leadingLetters 1 (trailingLetters 1 (prependLetters ![a, b] s))) t) =
          prependLetters ![a, b] t := fun a b t => by
      rw [← prependLetters_append, ← leadingLetters_add]
      exact congrArg (prependLetters · t) (leadingLetters_prependLetters _ s)
    simp only [key, h1]
    have hg : (fun t => leadingOperator (weightMatrix c d (nestedCap 1)) φ t) =
        ∑ a, ∑ b, d a b • fun t => φ (prependLetters ![a, b] t) := by
      funext t
      simp [leadingOperator_cap_apply]
    conv_rhs => rw [show leadingOperator (weightMatrix c d (nestedCap 1)) φ = _ from hg]
    simp

/-- Several shifts apply an operator behind the first letters. -/
theorem strandShift_sh_apply (h : IsSnakePair c d) (n : ℕ) (f : Module.End R ((ℕ → L) → R))
    (φ : (ℕ → L) → R) (s : ℕ → L) :
    h.strandShift.sh n f φ s =
      f (fun t => φ (prependLetters (leadingLetters n s) t)) (trailingLetters n s) := by
  induction n generalizing f φ s with
  | zero => simp
  | succ n ih =>
    rw [StrandShift.sh_succ, ih]
    show letterShift R L f _ _ = _
    rw [letterShift_apply, leadingLetters_add, trailingLetters_add]
    simp only [prependLetters_append]

/-- An operator on the first letters commutes past shifted ones. -/
theorem isHom_leadingOperator (h : IsSnakePair c d) (M : Matrix (Fin n → L) (Fin m → L) R) :
    h.strandShift.IsHom n m (leadingOperator M) := fun g => by
  refine LinearMap.ext fun φ => funext fun s => ?_
  simp only [Module.End.mul_apply, strandShift_sh_apply, leadingOperator_apply,
    leadingLetters_prependLetters, trailingLetters_prependLetters]
  have hg : (fun t => ∑ a : Fin n → L, M a (leadingLetters m s) * φ (prependLetters a t)) =
      ∑ a : Fin n → L, M a (leadingLetters m s) • fun t => φ (prependLetters a t) := by
    funext t
    simp
  rw [hg]
  simp

end PlanarMatching.IsSnakePair

namespace TL

variable (c d : L → L → R)

/-- The operator of a morphism of the Temperley–Lieb category with loop value `loopValue c d`. -/
def strandMap :
    (TLCat.of (loopValue c d) n ⟶ TLCat.of (loopValue c d) m) →ₗ[R]
      Module.End R ((ℕ → L) → R) :=
  leadingOperator ∘ₗ weightMap c d

/-- The operator of a diagram. -/
theorem strandMap_diagram (D : PlanarMatching n m) :
    strandMap c d (diagram (loopValue c d) D) = leadingOperator (weightMatrix c d D) :=
  congrArg leadingOperator (weightMap_diagram c d D)

/-- The identity goes to one. -/
@[simp] theorem strandMap_id (n : ℕ) :
    strandMap c d (𝟙 (TLCat.of (loopValue c d) n)) = 1 := by
  rw [← diagram_id, strandMap_diagram, weightMatrix_id, leadingOperator_one]

/-- The equality morphisms go to one. -/
@[simp] theorem strandMap_eqToHom
    (e : TLCat.of (loopValue c d) n = TLCat.of (loopValue c d) m) :
    strandMap c d (eqToHom e) = 1 := by
  obtain rfl : n = m := congrArg TLCat.n e
  rw [eqToHom_refl, strandMap_id]

variable {c d} (h : IsSnakePair c d)
include h

/-- Composites go to products in the opposite order. -/
theorem strandMap_comp (f : TLCat.of (loopValue c d) n ⟶ TLCat.of (loopValue c d) m)
    (g : TLCat.of (loopValue c d) m ⟶ TLCat.of (loopValue c d) k) :
    strandMap c d (f ≫ g) = strandMap c d g * strandMap c d f := by
  rw [strandMap, LinearMap.comp_apply, weightMap_comp h, leadingOperator_mul]
  rfl

/-- Juxtapositions go to products with the right factor shifted past the bottom of the left
one. -/
theorem strandMap_tensorHom {n' m' : ℕ}
    (f : TLCat.of (loopValue c d) n ⟶ TLCat.of (loopValue c d) m)
    (g : TLCat.of (loopValue c d) n' ⟶ TLCat.of (loopValue c d) m') :
    strandMap c d (tensorHom (loopValue c d) f g) =
      strandMap c d f * h.strandShift.sh n (strandMap c d g) := by
  refine LinearMap.ext fun φ => funext fun s => ?_
  simp only [strandMap, LinearMap.comp_apply, Module.End.mul_apply, leadingOperator_apply,
    h.strandShift_sh_apply, leadingLetters_prependLetters, trailingLetters_prependLetters]
  rw [sum_append]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [leadingLetters_add, weightMap_tensorHom, prependLetters_append, trailingLetters_add]
  ring

/-- Nested cups go to nested cups. -/
theorem strandMap_nestedCup : ∀ x : ℕ,
    strandMap c d (diagram (loopValue c d) (nestedCup x)) = h.strandShift.arcCup x := by
  have key : ∀ (x : ℕ) (φ : (ℕ → L) → R) (s : ℕ → L),
      strandMap c d (diagram (loopValue c d) (nestedCup x)) φ s =
        (∏ i : Fin x, c (s i) (s (x + i.rev))) * φ (trailingLetters (x + x) s) := by
    intro x φ s
    simp only [strandMap_diagram, leadingOperator_apply, Fintype.sum_unique, prependLetters_zero,
      leadingLetters_add, weightMatrix_nestedCup_apply]
    rfl
  intro x
  induction x with
  | zero =>
    refine LinearMap.ext fun φ => funext fun s => ?_
    rw [key]
    simp
  | succ x ih =>
    refine LinearMap.ext fun φ => funext fun s => ?_
    rw [StrandShift.arcCup_succ, Module.End.mul_apply, h.strandShift_sh_apply, key, ← ih]
    show _ = leadingOperator _ _ _
    rw [IsSnakePair.leadingOperator_cup_apply, key, Fin.prod_univ_castSucc, mul_assoc,
      mul_left_comm]
    congr 1
    · simp [trailingLetters]
    congr 1
    · refine prod_congr rfl fun i _ => ?_
      simp only [Fin.rev_castSucc, Fin.val_succ, Fin.val_rev, Fin.val_castSucc]
      refine congrArg₂ c ?_ ?_
      · simp [prependLetters, leadingLetters]
      · simp only [prependLetters, trailingLetters]
        rw [dif_neg (by omega)]
        exact congrArg s (by omega)
    · refine congrArg φ (funext fun i => ?_)
      simp only [prependLetters, trailingLetters]
      rw [dif_neg (by omega)]
      exact congrArg s (by omega)

/-- Nested caps go to nested caps. -/
theorem strandMap_nestedCap (x : ℕ) :
    strandMap c d (diagram (loopValue c d) (nestedCap x)) = h.strandShift.arcCap x := by
  set P := strandMap c d (diagram (loopValue c d) (nestedCap x)) with hP
  have hom : h.strandShift.IsHom (x + x) 0 P := by
    rw [hP, strandMap_diagram]
    exact h.isHom_leadingOperator _
  have zig : P * h.strandShift.sh x (h.strandShift.arcCup x) = 1 := by
    rw [hP, ← strandMap_nestedCup h]
    refine LinearMap.ext fun φ => funext fun s => ?_
    simp only [strandMap_diagram, Module.End.mul_apply, leadingOperator_apply, sum_append,
      trailingLetters_zero, weightMatrix_nestedCap_apply, h.strandShift_sh_apply,
      prependLetters_append, leadingLetters_prependLetters, trailingLetters_prependLetters,
      Fintype.sum_unique, prependLetters_zero, leadingLetters_add, trailingLetters_add,
      weightMatrix_nestedCup_apply]
    have hpair : ∀ a : Fin x → L, ∑ u : Fin x → L,
        (∏ i, d (a i) (u i.rev)) * ∏ i, c (u i) (leadingLetters x s i.rev) =
          if a = leadingLetters x s then 1 else 0 := fun a => by
      calc ∑ u : Fin x → L, (∏ i, d (a i) (u i.rev)) *
            ∏ i, c (u i) (leadingLetters x s i.rev)
          = ∑ u : Fin x → L, ∏ i, d (a i) (u i) * c (u i) (leadingLetters x s i) := by
            refine Fintype.sum_equiv (Equiv.arrowCongr Fin.revPerm (Equiv.refl L)) _ _ fun u => ?_
            rw [prod_mul_distrib, ← Equiv.prod_comp Fin.revPerm fun i => c (u i) _]
            simp
        _ = ∏ i, ∑ y, d (a i) y * c y (leadingLetters x s i) :=
            (Fintype.prod_sum fun i y => d (a i) y * c y (leadingLetters x s i)).symm
        _ = _ := by
            simp only [h.bottom]
            rw [Fintype.prod_boole]
            simp [funext_iff]
    simp only [← mul_assoc, ← sum_mul, hpair]
    simp [ite_mul]
  have zag : h.strandShift.sh x (h.strandShift.arcCap x) * h.strandShift.arcCup x = 1 := by
    simpa using h.strandShift.sh_arcCap_add_mul_arcCup x 0
  calc P = P * h.strandShift.sh x
        (h.strandShift.sh x (h.strandShift.arcCap x) * h.strandShift.arcCup x) := by
        rw [zag, map_one, mul_one]
    _ = P * h.strandShift.sh (x + x) (h.strandShift.arcCap x) *
        h.strandShift.sh x (h.strandShift.arcCup x) := by
        rw [map_mul, h.strandShift.sh_sh rfl, mul_assoc]
    _ = h.strandShift.arcCap x * (P * h.strandShift.sh x (h.strandShift.arcCup x)) := by
        rw [hom, StrandShift.sh_zero, mul_assoc]
    _ = h.strandShift.arcCap x := by rw [zig, mul_one]

/-- Closing an operator up by nested arcs gives the closure trace. -/
theorem arcCap_mul_strandMap_mul_arcCup
    (f : TLCat.of (loopValue c d) n ⟶ TLCat.of (loopValue c d) n) :
    h.strandShift.arcCap n * strandMap c d f * h.strandShift.arcCup n = closureTrace f • 1 := by
  have hf := congrArg (strandMap c d) (catTrace_eq_closureTrace_smul f)
  rw [map_smul] at hf
  refine Eq.trans ?_ (hf.trans (congrArg _ (strandMap_id c d 0)))
  change _ = strandMap c d (_ ≫ tensorHom _ (f ≫ 𝟙 _) _ ≫ _)
  rw [Category.comp_id]
  refine Eq.trans ?_ (congrArg (strandMap c d) (show
    diagram (loopValue c d) (nestedCup n) ≫
      tensorHom _ f (𝟙 (TLCat.of (loopValue c d) n)) ≫
        diagram (loopValue c d) (nestedCap n) = _ from rfl))
  rw [strandMap_comp h, strandMap_comp h, strandMap_tensorHom h, strandMap_id, map_one, mul_one,
    strandMap_nestedCup h, strandMap_nestedCap h]

end TL

section JonesWenzl

variable {K : Type*} [Field K] {L : Type*} [Fintype L] [DecidableEq L] {c d : L → L → K}
  (q : Kˣ)

/-- Wenzl's idempotents go to Wenzl's idempotents of the strands. -/
theorem TL.strandMap_jonesWenzl (h : IsSnakePair c d) (hδ : loopValue c d = -qInt q 2) :
    ∀ n : ℕ, strandMap c d (jonesWenzl (loopValue c d) n).asHom = h.strandShift.projection q n
  | 0 => (strandMap_id c d 0).trans (StrandShift.projection_zero q _).symm
  | 1 => (strandMap_id c d 1).trans (StrandShift.projection_one q _).symm
  | n + 2 => by
    have ih := TL.strandMap_jonesWenzl h hδ (n + 1)
    have h2 : -qInt q 2 = -((q : K) + ((q⁻¹ : Kˣ) : K)) := by
      simp [qInt, qNat, Finset.sum_range_succ]
    have hS : ∀ k : ℕ, (Polynomial.Chebyshev.S K k).eval (loopValue c d) =
        (-1) ^ k * qInt q (k + 1 : ℕ) := fun k => by
      rw [hδ, h2, chebyshevS_eval_neg_eq_qInt]
    have hcap : PlanarMatching.cap = nestedCap 1 := rfl
    have hcup : PlanarMatching.cup = nestedCup 1 := rfl
    have t : ∀ (T U : TLCat.of (loopValue c d) (n + 2) ⟶ TLCat.of (loopValue c d) (n + 2))
        (a : K),
        strandMap c d (T - a • (T ≫ U ≫ T)) = strandMap c d T -
          a • (strandMap c d T * strandMap c d U * strandMap c d T) := fun T U a => by
      rw [map_sub, map_smul, strandMap_comp h, strandMap_comp h]
    have hT : strandMap c d (tensorHom (loopValue c d) (n := n + 1) (m := n + 1)
        (jonesWenzl (loopValue c d) (n + 1)).asHom (𝟙 (TLCat.of (loopValue c d) 1))) =
          h.strandShift.projection q (n + 1) := by
      rw [strandMap_tensorHom h, ih, strandMap_id, map_one, mul_one]
    have hU : strandMap c d (tensorHom (loopValue c d) (n := n) (m := n) (n' := 2) (m' := 2)
        (𝟙 (TLCat.of (loopValue c d) n)) (diagram (loopValue c d) PlanarMatching.cap ≫
          diagram (loopValue c d) PlanarMatching.cup)) =
            h.strandShift.sh n (h.strandShift.cup * h.strandShift.cap) := by
      rw [strandMap_tensorHom h, strandMap_id, one_mul, strandMap_comp h, hcap, hcup]
      exact congrArg _ (congrArg₂ (· * ·) (strandMap_diagram c d _) (strandMap_diagram c d _))
    refine (congrArg _ (asHom_jonesWenzl_add_two n)).trans ((t _ _ _).trans ?_)
    refine (congrArg₂ (fun P U => P - _ • (P * U * P)) hT hU).trans ?_
    conv_rhs => rw [StrandShift.projection]
    rw [sub_eq_add_neg, Nat.add_sub_cancel]
    refine congrArg _ ((neg_smul _ _).symm.trans (congrArg (· • _) ?_))
    rw [hS, hS, Ring.inverse_eq_inv', mul_inv, ← inv_pow, show (-1 : K)⁻¹ = -1 by norm_num,
      div_eq_mul_inv, pow_succ]
    have h1 : ((-1 : K) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    linear_combination (qInt q (n + 1 : ℕ) * (qInt q (n + 1 + 1 : ℕ))⁻¹) * h1

end JonesWenzl

end Canon

end
