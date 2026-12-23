/-
The free module of lowering words over a highest weight of a quantum affine algebra.
-/
import Canon.Lemmas.QuantumLoop.CartanExchange
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.QuantumGroup.QuantumAffine
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The module of lowering words

Given a weight `wt` and scalars `η i r` for the `h_{i,r}`, the space on the words in the lowering
modes carries operators for all generators of the quantum affine algebra at `c = 1`: the lowering
modes prepend a letter, the Cartan generators pass the letters by their commutation rules, and the
raising modes are defined by their commutators with the lowering ones.  All the defining relations
hold, except the quadratic and Serre relations of the lowering modes and the Serre relation of the
raising ones.

## Main declarations

* `LoweringWord.lower`, `LoweringWord.kOp`, `LoweringWord.imag`, `LoweringWord.cartan`,
  `LoweringWord.raise`: the operators.
* `LoweringWord.eq_zero_of_comp_lower`: an operator is zero if it kills the empty word and commutes
  up to scalars with the lowering modes.
* `LoweringWord.cartan_exchange`, `LoweringWord.raise_quadratic`.
-/

namespace QuantumGroup

namespace QuantumAffine

namespace LoweringWord

open Module

variable {I : Type*} (C : CartanDatum I) (q : ℂˣ) (wt : I → ℤ) (η : I → ℤ → ℂ)
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (e : Basis (List (I × ℤ)) ℂ V)

/-- The coefficient `r⁻¹ [r a_ij]_{q_i}` of the commutator of `h_{i,r}` and `x_j`. -/
noncomputable def imagCoeff (i j : I) (r : ℤ) : ℂ :=
  (r : ℂ)⁻¹ * qInt (qPow C q i) (r * C.cartan i j)

/-- The lowering mode `x^-_{j,l}`. -/
noncomputable def lower (j : I) (l : ℤ) : Module.End ℂ V :=
  e.constr ℂ fun w => e ((j, l) :: w)

/-- The operator `k_i^s`. -/
noncomputable def kOp (s : ℤˣ) (i : I) : Module.End ℂ V :=
  e.constr ℂ fun w =>
    ((qPow C q i ^ ((s : ℤ) * (wt i - (w.map fun a => C.cartan i a.1).sum)) : ℂˣ) : ℂ) • e w

/-- The operator `h_{i,r}` on a word. -/
noncomputable def imagWord (i : I) (r : ℤ) : List (I × ℤ) → V
  | [] => η i r • e []
  | (j, l) :: w => lower e j l (imagWord i r w) - imagCoeff C q i j r • e ((j, l + r) :: w)

/-- The operator `h_{i,r}`. -/
noncomputable def imag (i : I) (r : ℤ) : Module.End ℂ V :=
  e.constr ℂ (imagWord C q η e i r)

/-- The series `s (q_i - q_i⁻¹) ∑ h_{i,s m} u^m`. -/
noncomputable def imagSeries (s : ℤˣ) (i : I) : PowerSeries (Module.End ℂ V) :=
  PowerSeries.mk fun m => if m = 0 then 0
    else (((s : ℤ) : ℂ) * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))) • imag C q η e i ((s : ℤ) * m)

/-- The operator `φ^s_{i,n}`. -/
noncomputable def cartan (s : ℤˣ) (i : I) (n : ℤ) : Module.End ℂ V :=
  if 0 ≤ (s : ℤ) * n then
    kOp C q wt e s i * QuantumLoop.expCoeff ℂ (imagSeries C q η e s i) ((s : ℤ) * n).toNat
  else 0

/-- The difference `φ^+_{i,n} - φ^-_{i,n}`. -/
noncomputable def psi (i : I) (n : ℤ) : Module.End ℂ V :=
  cartan C q wt η e 1 i n - cartan C q wt η e (-1) i n

section raise

variable [DecidableEq I]

/-- The raising mode `x^+_{p,a}` on a word. -/
noncomputable def raiseWord (p : I) (a : ℤ) : List (I × ℤ) → V
  | [] => 0
  | (j, l) :: w => lower e j l (raiseWord p a w) +
      if p = j then ((qPow C q p : ℂ) - ((qPow C q p)⁻¹ : ℂˣ))⁻¹ •
        psi C q wt η e p (a + l) (e w) else 0

/-- The raising mode `x^+_{p,a}`. -/
noncomputable def raise (p : I) (a : ℤ) : Module.End ℂ V :=
  e.constr ℂ (raiseWord C q wt η e p a)

end raise

variable {C q wt η} {e}

/-- The lowering modes prepend a letter. -/
@[simp]
theorem lower_basis (j : I) (l : ℤ) (w : List (I × ℤ)) : lower e j l (e w) = e ((j, l) :: w) := by
  simp [lower]

/-- An operator is zero if it kills the empty word and commutes with the lowering modes up to
scalars. -/
theorem eq_zero_of_comp_lower {D : Module.End ℂ V} (h0 : D (e []) = 0)
    (h : ∀ j l, ∃ c : ℂ, D * lower e j l = c • (lower e j l * D)) : D = 0 := by
  refine e.ext fun w => ?_
  induction w with
  | nil => simpa using h0
  | cons x w ih =>
    obtain ⟨c, hc⟩ := h x.1 x.2
    have := LinearMap.congr_fun hc (e w)
    simp only [LinearMap.zero_apply] at ih
    simpa [ih] using this

/-- The zero modes on a word. -/
@[simp]
theorem kOp_basis (s : ℤˣ) (i : I) (w : List (I × ℤ)) :
    kOp C q wt e s i (e w) =
      ((qPow C q i ^ ((s : ℤ) * (wt i - (w.map fun a => C.cartan i a.1).sum)) : ℂˣ) : ℂ) • e w := by
  simp [kOp]

/-- The zero modes pass a lowering mode with a power of `q_i`. -/
theorem kOp_mul_lower (s : ℤˣ) (i j : I) (l : ℤ) :
    kOp C q wt e s i * lower e j l =
      ((qPow C q i ^ (-((s : ℤ) * C.cartan i j)) : ℂˣ) : ℂ) •
        (lower e j l * kOp C q wt e s i) := by
  refine e.ext fun w => ?_
  simp only [Module.End.mul_apply, LinearMap.smul_apply, lower_basis, kOp_basis, map_smul,
    smul_smul, List.map_cons, List.sum_cons, ← Units.val_mul, ← zpow_add]
  congr 3
  ring

/-- The zero modes of opposite signs are inverse. -/
theorem kOp_mul_kOp_neg (s : ℤˣ) (i : I) : kOp C q wt e s i * kOp C q wt e (-s) i = 1 := by
  refine e.ext fun w => ?_
  simp only [Module.End.mul_apply, kOp_basis, map_smul, Module.End.one_apply, smul_smul,
    ← Units.val_mul, ← zpow_add]
  simp

/-- The zero modes commute. -/
theorem kOp_comm (s t : ℤˣ) (i j : I) : Commute (kOp C q wt e s i) (kOp C q wt e t j) := by
  refine e.ext fun w => ?_
  simp only [Module.End.mul_apply, kOp_basis, map_smul, smul_smul]
  rw [mul_comm]

/-- `h_{i,r}` passes a lowering mode with its shift. -/
theorem imag_mul_lower (i j : I) (r l : ℤ) :
    imag C q η e i r * lower e j l =
      lower e j l * imag C q η e i r - imagCoeff C q i j r • lower e j (l + r) := by
  refine e.ext fun w => ?_
  simp [imag, imagWord]

/-- The `h`'s commute. -/
theorem imag_comm (i j : I) (r t : ℤ) :
    Commute (imag C q η e i r) (imag C q η e j t) := by
  rw [Commute, SemiconjBy, ← sub_eq_zero]
  refine eq_zero_of_comp_lower (e := e) ?_ fun p l => ⟨1, ?_⟩
  · simp [imag, imagWord, smul_smul, mul_comm]
  · have key : ∀ (a b : I) (u w : ℤ), imag C q η e a u * imag C q η e b w * lower e p l =
        lower e p l * imag C q η e a u * imag C q η e b w -
          imagCoeff C q a p u • (lower e p (l + u) * imag C q η e b w) -
          imagCoeff C q b p w • (lower e p (l + w) * imag C q η e a u -
            imagCoeff C q a p u • lower e p (l + w + u)) := fun a b u w => by
      rw [mul_assoc, imag_mul_lower, mul_sub, mul_smul_comm, imag_mul_lower, ← mul_assoc,
        imag_mul_lower, sub_mul, smul_mul_assoc]
    rw [sub_mul, key, key, one_smul, mul_sub, ← mul_assoc, ← mul_assoc, add_right_comm l r t]
    module

/-- The zero modes commute with the `h`'s. -/
theorem kOp_imag_comm (s : ℤˣ) (i j : I) (r : ℤ) :
    Commute (kOp C q wt e s i) (imag C q η e j r) := by
  rw [Commute, SemiconjBy, ← sub_eq_zero]
  refine eq_zero_of_comp_lower (e := e) ?_ fun p l =>
    ⟨((qPow C q i ^ (-((s : ℤ) * C.cartan i p)) : ℂˣ) : ℂ), ?_⟩
  · simp [imag, imagWord, smul_smul, mul_comm]
  · rw [sub_mul, mul_assoc, imag_mul_lower, mul_sub, ← mul_assoc, kOp_mul_lower, mul_smul_comm,
      kOp_mul_lower, smul_mul_assoc, mul_assoc (imag C q η e j r), kOp_mul_lower, mul_smul_comm,
      ← mul_assoc, imag_mul_lower, sub_mul, smul_mul_assoc, mul_sub, ← mul_assoc, ← mul_assoc]
    module

/-- An element that commutes with the coefficients of a series commutes with its exponential. -/
theorem commute_expCoeff {A : Type*} [Ring A] [Algebra ℂ A] {a : A} {G : PowerSeries A}
    (h : ∀ m, Commute a (PowerSeries.coeff m G)) (n : ℕ) :
    Commute a (QuantumLoop.expCoeff ℂ G n) := by
  refine Commute.sum_right _ _ _ fun l _ => Commute.smul_right ?_ _
  clear ‹l ∈ _›
  induction l generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs
    exacts [Commute.one_right a, Commute.zero_right a]
  | succ l ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    exact Commute.sum_right _ _ _ fun p _ => (ih p.1).mul_right (h p.2)

/-- A subalgebra that contains the zero modes and the `h`'s contains the `φ^s_{i,n}`. -/
theorem cartan_mem_subalgebra (S : Subalgebra ℂ (Module.End ℂ V))
    (hk : ∀ s i, kOp C q wt e s i ∈ S) (hh : ∀ i r, imag C q η e i r ∈ S) (s : ℤˣ) (i : I) (n : ℤ) :
    cartan C q wt η e s i n ∈ S := by
  unfold cartan
  split_ifs
  · refine mul_mem (hk s i) (sum_mem fun l _ => S.smul_mem ?_ _)
    clear ‹l ∈ _›
    generalize ((s : ℤ) * n).toNat = N
    induction l generalizing N with
    | zero =>
      rw [pow_zero, PowerSeries.coeff_one]
      split_ifs
      exacts [one_mem S, zero_mem S]
    | succ l ih =>
      rw [pow_succ, PowerSeries.coeff_mul]
      refine sum_mem fun p _ => mul_mem (ih p.1) ?_
      rw [imagSeries, PowerSeries.coeff_mk]
      split_ifs
      exacts [zero_mem S, S.smul_mem (hh i _) _]
  · exact zero_mem S

/-- An operator that commutes with the zero modes and the `h`'s commutes with `φ^s_{i,n}`. -/
theorem commute_cartan {D : Module.End ℂ V} (hk : ∀ s i, Commute D (kOp C q wt e s i))
    (hh : ∀ i r, Commute D (imag C q η e i r)) (s : ℤˣ) (i : I) (n : ℤ) :
    Commute D (cartan C q wt η e s i n) := by
  rw [cartan]
  split_ifs
  · refine (hk s i).mul_right (commute_expCoeff (fun m => ?_) _)
    rw [imagSeries, PowerSeries.coeff_mk]
    split_ifs
    exacts [Commute.zero_right _, (hh _ _).smul_right _]
  · exact Commute.zero_right _

/-- The zero modes commute with `φ^s_{i,n}`. -/
theorem kOp_cartan_comm (t : ℤˣ) (j : I) (s : ℤˣ) (i : I) (n : ℤ) :
    Commute (kOp C q wt e t j) (cartan C q wt η e s i n) :=
  commute_cartan (fun s i => kOp_comm t s j i) (fun i r => kOp_imag_comm t j i r) s i n

/-- The `h`'s commute with `φ^s_{i,n}`. -/
theorem imag_cartan_comm (j : I) (r : ℤ) (s : ℤˣ) (i : I) (n : ℤ) :
    Commute (imag C q η e j r) (cartan C q wt η e s i n) :=
  commute_cartan (fun s i => (kOp_imag_comm s i j r).symm) (fun i t => imag_comm j i r t) s i n

/-- `φ^s_{i,0} = k_i^s`. -/
theorem cartan_zero (s : ℤˣ) (i : I) : cartan C q wt η e s i 0 = kOp C q wt e s i := by
  simp [cartan, QuantumLoop.expCoeff]

/-- The exchange relation of `φ^s_i` with a current on which the zero modes and the `h`'s act with
the sign `σ`. -/
theorem cartan_exchange (σ : ℤ) {i j : I} (x : ℤ → Module.End ℂ V)
    (hk : ∀ (s : ℤˣ) l, kOp C q wt e s i * x l =
      ((qPow C q i ^ ((s : ℤ) * (σ * C.cartan i j)) : ℂˣ) : ℂ) • (x l * kOp C q wt e s i))
    (hh : ∀ (r l : ℤ), r ≠ 0 → imag C q η e i r * x l - x l * imag C q η e i r =
      ((σ : ℂ) * imagCoeff C q i j r) • x (l + r))
    (hσ : σ = 1 ∨ σ = -1) (s : ℤˣ) (n l : ℤ) :
    cartan C q wt η e s i (n + 1) * x l -
        ((qPow C q i ^ (σ * C.cartan i j) : ℂˣ) : ℂ) • (cartan C q wt η e s i n * x (l + 1)) =
      ((qPow C q i ^ (σ * C.cartan i j) : ℂˣ) : ℂ) • (x l * cartan C q wt η e s i (n + 1)) -
        x (l + 1) * cartan C q wt η e s i n := by
  set v := qPow C q i
  set t : ℂ := ((v ^ (σ * C.cartan i j) : ℂˣ) : ℂ) with ht
  have hsc : ∀ (u : ℤˣ) (m : ℕ), ((m + 1 : ℕ) : ℂ) *
      ((((u : ℤ) : ℂ) * ((v : ℂ) - ((v⁻¹ : ℂˣ) : ℂ))) *
        ((σ : ℂ) * imagCoeff C q i j ((u : ℤ) * (m + 1 : ℕ)))) =
      ((v ^ ((u : ℤ) * (m + 1 : ℕ) * (σ * C.cartan i j)) : ℂˣ) : ℂ) -
        ((v ^ (-((u : ℤ) * (m + 1 : ℕ) * (σ * C.cartan i j))) : ℂˣ) : ℂ) := by
    intro u m
    rw [← sub_inv_mul_qInt, imagCoeff]
    have hσ' : qInt v ((u : ℤ) * (m + 1 : ℕ) * (σ * C.cartan i j)) =
        (σ : ℂ) * qInt v ((u : ℤ) * (m + 1 : ℕ) * C.cartan i j) := by
      rcases hσ with rfl | rfl <;> simp [qInt_neg]
    rw [hσ']
    have hu : ((u : ℤ) : ℂ) * ((((u : ℤ) * (m + 1 : ℕ) : ℤ) : ℂ))⁻¹ =
        (((m + 1 : ℕ) : ℂ))⁻¹ := by
      rcases Int.units_eq_one_or u with rfl | rfl
      · simp
      · have : ((((-1 : ℤˣ) : ℤ) * (m + 1 : ℕ) : ℤ) : ℂ) = -((m + 1 : ℕ) : ℂ) := by simp
        rw [this, inv_neg]
        simp
    calc _ = ((m + 1 : ℕ) : ℂ) * (((u : ℤ) : ℂ) * ((((u : ℤ) * (m + 1 : ℕ) : ℤ) : ℂ))⁻¹) *
          (((v : ℂ) - ((v⁻¹ : ℂˣ) : ℂ)) *
            ((σ : ℂ) * qInt v ((u : ℤ) * (m + 1 : ℕ) * C.cartan i j))) := by ring
      _ = _ := by rw [hu, mul_inv_cancel₀ (Nat.cast_ne_zero.2 m.succ_ne_zero), one_mul]
  have hG : ∀ (u : ℤˣ) (m : ℕ) (l : ℤ), ((m + 1 : ℕ) : ℂ) •
      (PowerSeries.coeff (m + 1) (imagSeries C q η e u i) * x l -
        x l * PowerSeries.coeff (m + 1) (imagSeries C q η e u i)) =
      (((v ^ ((u : ℤ) * (m + 1 : ℕ) * (σ * C.cartan i j)) : ℂˣ) : ℂ) -
        ((v ^ (-((u : ℤ) * (m + 1 : ℕ) * (σ * C.cartan i j))) : ℂˣ) : ℂ)) •
          x (l + (u : ℤ) * (m + 1 : ℕ)) := fun u m l => by
    have h' := hh _ l (mul_ne_zero u.ne_zero (Nat.cast_ne_zero.2 m.succ_ne_zero))
    rw [imagSeries, PowerSeries.coeff_mk, if_neg m.succ_ne_zero, ← hsc u m]
    simp only [smul_mul_assoc, mul_smul_comm]
    linear_combination (norm := module) ((((m + 1 : ℕ) : ℂ)) *
      (((u : ℤ) : ℂ) * ((v : ℂ) - ((v⁻¹ : ℂˣ) : ℂ)))) • h'
  have hcomm : ∀ (u : ℤˣ) (a b : ℕ), Commute (PowerSeries.coeff a (imagSeries C q η e u i))
      (PowerSeries.coeff b (imagSeries C q η e u i)) := fun u a b => by
    simp only [imagSeries, PowerSeries.coeff_mk]
    split_ifs
    exacts [Commute.zero_left _, Commute.zero_left _, Commute.zero_right _,
      ((imag_comm i i _ _).smul_left _).smul_right _]
  have h0 : ∀ u, PowerSeries.coeff 0 (imagSeries C q η e u i) = 0 := fun u => by simp [imagSeries]
  have hpow : ∀ (m : ℕ), t ^ m = ((v ^ ((m : ℤ) * (σ * C.cartan i j)) : ℂˣ) : ℂ) ∧
      t⁻¹ ^ m = ((v ^ (-((m : ℤ) * (σ * C.cartan i j))) : ℂˣ) : ℂ) := fun m => by
    rw [ht]
    rw [← Units.val_inv_eq_inv_val, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
      ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_mul, ← zpow_mul]
    constructor <;> congr 2 <;> ring
  rcases Int.units_eq_one_or s with rfl | rfl
  · have h := QuantumLoop.exchange_expCoeff (t := t) (k := kOp C q wt e 1 i) (Units.ne_zero _)
      (h0 1) (hcomm 1) x (fun l => by rw [hk, ht]; simp) (fun m l => by
        rw [hG, (hpow (m + 1)).1, (hpow (m + 1)).2]
        simp) n l
    simpa [cartan] using h
  · have h := QuantumLoop.exchange_expCoeff_neg (t := t) (k := kOp C q wt e (-1) i)
      (Units.ne_zero _)
      (h0 (-1)) (hcomm (-1)) x (fun l => by
        rw [hk, ht, ← Units.val_inv_eq_inv_val, ← zpow_neg]
        simp) (fun m l => by
        rw [hG, (hpow (m + 1)).1, (hpow (m + 1)).2,
          show ((-1 : ℤˣ) : ℤ) * (m + 1 : ℕ) * (σ * C.cartan i j) =
            -((m + 1 : ℕ) * (σ * C.cartan i j)) by push_cast; ring,
          neg_neg, show l + ((-1 : ℤˣ) : ℤ) * (m + 1 : ℕ) = l - ((m : ℤ) + 1) by push_cast; ring])
        n l
    simpa [cartan] using h

/-- The exchange relation of `φ^s_i` with a lowering current. -/
theorem cartan_exchange_lower (s : ℤˣ) (i j : I) (n l : ℤ) :
    cartan C q wt η e s i (n + 1) * lower e j l -
        ((qPow C q i ^ (-C.cartan i j) : ℂˣ) : ℂ) • (cartan C q wt η e s i n * lower e j (l + 1)) =
      ((qPow C q i ^ (-C.cartan i j) : ℂˣ) : ℂ) • (lower e j l * cartan C q wt η e s i (n + 1)) -
        lower e j (l + 1) * cartan C q wt η e s i n := by
  have h := cartan_exchange (C := C) (q := q) (wt := wt) (η := η) (e := e) (-1) (i := i) (j := j)
    (lower e j)
    (fun s l => by simpa using kOp_mul_lower s i j l)
    (fun r l _ => by simp [imag_mul_lower]) (.inr rfl) s n l
  simpa using h

/-- The exchange relation of `ψ_i` with a lowering current. -/
theorem psi_exchange_lower (i j : I) (n l : ℤ) :
    psi C q wt η e i (n + 1) * lower e j l -
        ((qPow C q i ^ (-C.cartan i j) : ℂˣ) : ℂ) • (psi C q wt η e i n * lower e j (l + 1)) =
      ((qPow C q i ^ (-C.cartan i j) : ℂˣ) : ℂ) • (lower e j l * psi C q wt η e i (n + 1)) -
        lower e j (l + 1) * psi C q wt η e i n := by
  simp only [psi, sub_mul, mul_sub, smul_sub]
  linear_combination (norm := module) cartan_exchange_lower (wt := wt) (η := η) (e := e) 1 i j n l -
    cartan_exchange_lower (wt := wt) (η := η) (e := e) (-1) i j n l

section raiseRelations

variable [DecidableEq I]

/-- The raising modes kill the empty word. -/
@[simp]
theorem raise_basis_nil (p : I) (a : ℤ) : raise C q wt η e p a (e []) = 0 := by
  simp [raise, raiseWord]

/-- The commutator of a raising with a lowering mode. -/
theorem raise_mul_lower (p j : I) (a l : ℤ) :
    raise C q wt η e p a * lower e j l = lower e j l * raise C q wt η e p a +
      if p = j then ((qPow C q p : ℂ) - ((qPow C q p)⁻¹ : ℂˣ))⁻¹ • psi C q wt η e p (a + l)
      else 0 := by
  refine e.ext fun w => ?_
  split_ifs with h <;>
    simp [raise, raiseWord, h]

/-- The zero modes pass a raising mode with a power of `q_i`. -/
theorem kOp_mul_raise (s : ℤˣ) (i p : I) (a : ℤ) :
    kOp C q wt e s i * raise C q wt η e p a =
      ((qPow C q i ^ ((s : ℤ) * C.cartan i p) : ℂˣ) : ℂ) •
        (raise C q wt η e p a * kOp C q wt e s i) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_comp_lower (e := e) ?_ fun j l =>
    ⟨((qPow C q i ^ (-((s : ℤ) * C.cartan i j)) : ℂˣ) : ℂ), ?_⟩
  · simp
  · simp only [sub_mul, mul_sub, mul_assoc, smul_mul_assoc, kOp_mul_lower, raise_mul_lower,
      mul_smul_comm]
    simp only [mul_add, ← mul_assoc, kOp_mul_lower, raise_mul_lower, smul_mul_assoc,
      add_mul]
    split_ifs with h
    · subst h
      rw [mul_smul_comm, smul_mul_assoc,
        show kOp C q wt e s i * psi C q wt η e p (a + l) = psi C q wt η e p (a + l) * kOp C q wt e s i from
          ((kOp_cartan_comm s i 1 p _).sub_right (kOp_cartan_comm s i (-1) p _)).eq]
      have hv : ((qPow C q i ^ ((s : ℤ) * C.cartan i p) : ℂˣ) : ℂ) *
          ((qPow C q i ^ (-((s : ℤ) * C.cartan i p)) : ℂˣ) : ℂ) = 1 := by
        rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
      linear_combination (norm := module) -(congrArg (fun z : ℂ => z •
        (((qPow C q p : ℂ) - ((qPow C q p)⁻¹ : ℂˣ))⁻¹ •
          (psi C q wt η e p (a + l) * kOp C q wt e s i))) hv)
    · simp only [zero_mul, mul_zero]
      module

/-- `h_{i,r}` passes a raising mode with its shift. -/
theorem imag_mul_raise (i p : I) (r a : ℤ) :
    imag C q η e i r * raise C q wt η e p a =
      raise C q wt η e p a * imag C q η e i r + imagCoeff C q i p r • raise C q wt η e p (a + r) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_comp_lower (e := e) ?_ fun j l => ⟨1, ?_⟩
  · simp [imag, imagWord]
  · simp only [one_smul, sub_mul, add_mul, mul_sub, mul_add, mul_assoc, smul_mul_assoc,
      imag_mul_lower, raise_mul_lower, mul_smul_comm]
    simp only [← mul_assoc, imag_mul_lower, raise_mul_lower, smul_mul_assoc,
      sub_mul, add_mul]
    split_ifs with h
    · subst h
      rw [mul_smul_comm, smul_mul_assoc, add_right_comm a r l, ← add_assoc a l r,
        show imag C q η e i r * psi C q wt η e p (a + l) = psi C q wt η e p (a + l) * imag C q η e i r from
          ((imag_cartan_comm i r 1 p _).sub_right (imag_cartan_comm i r (-1) p _)).eq]
      module
    · simp only [zero_mul, mul_zero]
      module

/-- The exchange relation of `φ^s_i` with a raising current. -/
theorem cartan_exchange_raise (s : ℤˣ) (i p : I) (n l : ℤ) :
    cartan C q wt η e s i (n + 1) * raise C q wt η e p l -
        ((qPow C q i ^ C.cartan i p : ℂˣ) : ℂ) •
          (cartan C q wt η e s i n * raise C q wt η e p (l + 1)) =
      ((qPow C q i ^ C.cartan i p : ℂˣ) : ℂ) •
          (raise C q wt η e p l * cartan C q wt η e s i (n + 1)) -
        raise C q wt η e p (l + 1) * cartan C q wt η e s i n := by
  have h := cartan_exchange (C := C) (q := q) (wt := wt) (η := η) (e := e) 1 (i := i) (j := p)
    (raise C q wt η e p) (fun s l => by simpa using kOp_mul_raise s i p l)
    (fun r l _ => by simp [imag_mul_raise]) (.inl rfl) s n l
  simpa using h

/-- The exchange relation of `ψ_i` with a raising current. -/
theorem psi_exchange_raise (i p : I) (n l : ℤ) :
    psi C q wt η e i (n + 1) * raise C q wt η e p l -
        ((qPow C q i ^ C.cartan i p : ℂˣ) : ℂ) • (psi C q wt η e i n * raise C q wt η e p (l + 1)) =
      ((qPow C q i ^ C.cartan i p : ℂˣ) : ℂ) • (raise C q wt η e p l * psi C q wt η e i (n + 1)) -
        raise C q wt η e p (l + 1) * psi C q wt η e i n := by
  simp only [psi, sub_mul, mul_sub, smul_sub]
  linear_combination (norm := module) cartan_exchange_raise (wt := wt) (η := η) (e := e) 1 i p n l -
    cartan_exchange_raise (wt := wt) (η := η) (e := e) (-1) i p n l

omit [DecidableEq I] in
/-- `q_i ^ a_ij = q_j ^ a_ji`. -/
theorem qPow_zpow_cartan_symm (i j : I) :
    qPow C q i ^ C.cartan i j = qPow C q j ^ C.cartan j i := by
  rw [qPow, qPow, ← zpow_natCast q (C.d i), ← zpow_natCast q (C.d j), ← zpow_mul, ← zpow_mul,
    C.symm i j]

/-- The quadratic relation of the raising modes. -/
theorem raise_quadratic (i j : I) (r l : ℤ) :
    raise C q wt η e i (r + 1) * raise C q wt η e j l -
        ((qPow C q i ^ C.cartan i j : ℂˣ) : ℂ) •
          (raise C q wt η e j l * raise C q wt η e i (r + 1)) =
      ((qPow C q i ^ C.cartan i j : ℂˣ) : ℂ) •
          (raise C q wt η e i r * raise C q wt η e j (l + 1)) -
        raise C q wt η e j (l + 1) * raise C q wt η e i r := by
  rw [← sub_eq_zero]
  refine eq_zero_of_comp_lower (e := e) ?_ fun p b => ⟨1, ?_⟩
  · simp [raise_basis_nil]
  have key : ∀ (k k' : I) (u w : ℤ), raise C q wt η e k u * raise C q wt η e k' w * lower e p b =
      lower e p b * (raise C q wt η e k u * raise C q wt η e k' w) +
        (if k = p then ((qPow C q k : ℂ) - ((qPow C q k)⁻¹ : ℂˣ))⁻¹ •
          psi C q wt η e k (u + b) else 0) * raise C q wt η e k' w +
        raise C q wt η e k u * (if k' = p then ((qPow C q k' : ℂ) - ((qPow C q k')⁻¹ : ℂˣ))⁻¹ •
          psi C q wt η e k' (w + b) else 0) := fun k k' u w => by
    rw [mul_assoc, raise_mul_lower, mul_add, ← mul_assoc, raise_mul_lower, add_mul, mul_assoc]
  simp only [sub_mul, smul_mul_assoc, key, one_smul, mul_sub, mul_smul_comm]
  split_ifs with h₁ h₂ h₂
  · subst h₁; subst h₂
    have hx := psi_exchange_raise (C := C) (q := q) (wt := wt) (η := η) (e := e) j j (r + b) l
    have hx' := psi_exchange_raise (C := C) (q := q) (wt := wt) (η := η) (e := e) j j (l + b) r
    simp only [mul_smul_comm, smul_mul_assoc, show r + 1 + b = r + b + 1 by ring,
      show l + 1 + b = l + b + 1 by ring]
    linear_combination (norm := module)
      ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ))⁻¹ • hx +
        ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ))⁻¹ • hx'
  · subst h₁
    have hx := psi_exchange_raise (C := C) (q := q) (wt := wt) (η := η) (e := e) i j (r + b) l
    simp only [mul_smul_comm, smul_mul_assoc, mul_zero, zero_mul,
      show r + 1 + b = r + b + 1 by ring]
    linear_combination (norm := module) ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ • hx
  · subst h₂
    have hx := psi_exchange_raise (C := C) (q := q) (wt := wt) (η := η) (e := e) j i (l + b) r
    rw [qPow_zpow_cartan_symm j i] at hx
    simp only [mul_smul_comm, smul_mul_assoc, mul_zero, zero_mul,
      show l + 1 + b = l + b + 1 by ring]
    linear_combination (norm := module) ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ))⁻¹ • hx
  · simp only [mul_zero, zero_mul]
    module

end raiseRelations

end LoweringWord

end QuantumAffine

end QuantumGroup
