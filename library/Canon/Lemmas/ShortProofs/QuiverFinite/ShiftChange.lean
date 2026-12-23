/-
A linear change of variables among shifts of exponents by ℓ.
-/
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Data.Finsupp.Basic

/-!
# A change of variables among shifts by `ℓ`

On `(Fin N → ℕ) →₀ E` the shifts `S_i` of the exponents by `ℓ` in one place form a regular sequence
in every order.  So do `∑ T_ij S_i` for an invertible matrix `T` with commuting entries.

* `ShortProofs.QuiverFinite.ShiftChange.op`: the operators `∑ T_ij S_i`.
* `ShortProofs.QuiverFinite.ShiftChange.mem_of_op_apply_mem`: their regularity.
-/

noncomputable section

open Finset

namespace ShortProofs.QuiverFinite.ShiftChange

variable (k : Type*) [CommRing k] {E : Type*} [Ring E] [Algebra k E] {N : ℕ} (ℓ : ℕ)

variable (E) in
/-- The shift of the exponents by `ℓ` at the place `i`. -/
def shift (i : Fin N) : Module.End k ((Fin N → ℕ) →₀ E) :=
  Finsupp.lmapDomain E k fun m => m + Pi.single i ℓ

variable (N) in
/-- Left multiplication of all coefficients. -/
def coeffMul (c : E) : Module.End k ((Fin N → ℕ) →₀ E) :=
  Finsupp.mapRange.linearMap (LinearMap.mulLeft k c)

/-- The operator `∑ T_ij S_i`. -/
def op (T : Matrix (Fin N) (Fin N) E) (j : Fin N) : Module.End k ((Fin N → ℕ) →₀ E) :=
  ∑ i, coeffMul k N (T i j) * shift k E ℓ i

variable {k ℓ}

theorem coeffMul_single (c : E) (m : Fin N → ℕ) (e : E) :
    coeffMul k N c (Finsupp.single m e) = Finsupp.single m (c * e) := by
  simp [coeffMul]

theorem shift_single (i : Fin N) (m : Fin N → ℕ) (e : E) :
    shift k E ℓ i (Finsupp.single m e) = Finsupp.single (m + Pi.single i ℓ) e := by
  simp [shift]

theorem op_single (T : Matrix (Fin N) (Fin N) E) (j : Fin N) (m : Fin N → ℕ) (e : E) :
    op k ℓ T j (Finsupp.single m e) =
      ∑ i, Finsupp.single (m + Pi.single i ℓ) (T i j * e) := by
  simp [op, shift_single, coeffMul_single]

/-- Two coefficient operators compose. -/
theorem coeffMul_mul (a b : E) : coeffMul k N (a * b) = coeffMul k N a * coeffMul k N b :=
  Finsupp.lhom_ext fun m e => by
    simp [coeffMul_single, mul_assoc]

theorem coeffMul_sum {ι : Type*} (s : Finset ι) (f : ι → E) :
    coeffMul k N (∑ i ∈ s, f i) = ∑ i ∈ s, coeffMul k N (f i) :=
  Finsupp.lhom_ext fun m e => by
    simp [coeffMul_single, Finset.sum_mul, Finsupp.single_finsetSum]

theorem shift_mul_coeffMul (i : Fin N) (c : E) :
    shift k E ℓ i * coeffMul k N c = coeffMul k N c * shift k E ℓ i :=
  Finsupp.lhom_ext fun m e => by simp [coeffMul_single, shift_single]

variable {T T' : Matrix (Fin N) (Fin N) E}

/-- A coefficient commuting with the matrix commutes with the operators. -/
theorem commute_coeffMul_op {c : E} (hc : ∀ i j, Commute c (T i j)) (j : Fin N) :
    Commute (coeffMul k N c) (op k ℓ T j) :=
  Finsupp.lhom_ext fun m e => by
    simp [op_single, coeffMul_single, ← mul_assoc, (hc _ j).eq]

/-- The operators of a matrix with commuting entries commute. -/
theorem commute_op (hT : ∀ a b i j, Commute (T a b) (T i j)) (i j : Fin N) :
    Commute (op k ℓ T i) (op k ℓ T j) := by
  refine Commute.sum_left _ _ _ fun a _ => (commute_coeffMul_op (hT a i) j).mul_left ?_
  refine Commute.sum_right _ _ _ fun b _ => Commute.mul_right (shift_mul_coeffMul a _) ?_
  exact Finsupp.lhom_ext fun m e => by simp [shift_single, add_right_comm]

/-- The product of powers of the operators. -/
def opMonomial (hT : ∀ a b i j, Commute (T a b) (T i j)) :
    (Fin N → Multiplicative ℕ) →* Module.End k ((Fin N → ℕ) →₀ E) :=
  MonoidHom.noncommPiCoprod (fun i => powersHom _ (op k ℓ T i))
    fun i j _ x y => ((commute_op hT i j).pow_pow x.toAdd y.toAdd : _)

variable (k ℓ) in
/-- The change of variables `S_i ↦ ∑ T_ai S_a`, fixed on exponents below `ℓ`. -/
def change (T : Matrix (Fin N) (Fin N) E) (hT : ∀ a b i j, Commute (T a b) (T i j)) :
    Module.End k ((Fin N → ℕ) →₀ E) :=
  Finsupp.lsum ℕ fun m => opMonomial (k := k) (ℓ := ℓ) hT (fun i => .ofAdd (m i / ℓ)) ∘ₗ
    Finsupp.lsingle fun i => m i % ℓ

variable (hT : ∀ a b i j, Commute (T a b) (T i j))

theorem change_single (m : Fin N → ℕ) (e : E) :
    change k ℓ T hT (Finsupp.single m e) =
      opMonomial (k := k) (ℓ := ℓ) hT (fun i => .ofAdd (m i / ℓ))
        (Finsupp.single (fun i => m i % ℓ) e) := by
  simp [change]

/-- The change fixes the exponents below `ℓ`. -/
theorem change_single_of_lt {m : Fin N → ℕ} (hm : ∀ i, m i < ℓ) (e : E) :
    change k ℓ T hT (Finsupp.single m e) = Finsupp.single m e := by
  rw [change_single, show (fun i => Multiplicative.ofAdd (m i / ℓ)) = 1 from
      funext fun i => by simp [Nat.div_eq_of_lt (hm i)],
    show (fun i => m i % ℓ) = m from funext fun i => Nat.mod_eq_of_lt (hm i), map_one]
  rfl

/-- The change carries the shift to the operator. -/
theorem change_shift (hℓ : ℓ ≠ 0) (i : Fin N) :
    change k ℓ T hT * shift k E ℓ i = op k ℓ T i * change k ℓ T hT := by
  refine Finsupp.lhom_ext fun m e => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, shift_single, change_single, change_single,
    ← Module.End.mul_apply (f := op k ℓ T i)]
  have e1 : (fun a => (m + Pi.single i ℓ : Fin N → ℕ) a % ℓ) = fun a => m a % ℓ :=
    funext fun a => by
    rcases eq_or_ne a i with rfl | h <;> simp [*]
  have e2 : (fun a => Multiplicative.ofAdd ((m + Pi.single i ℓ : Fin N → ℕ) a / ℓ)) =
      Pi.mulSingle i (.ofAdd 1) * fun a => .ofAdd (m a / ℓ) := funext fun a => by
    rcases eq_or_ne a i with rfl | h
    · simp only [Pi.add_apply, Pi.single_eq_same, Pi.mul_apply, Pi.mulSingle_eq_same,
        ← ofAdd_add, Nat.add_div_right _ (Nat.pos_of_ne_zero hℓ)]
      congr 1
      omega
    · simp [h]
  rw [e1, e2, map_mul]
  congr 2
  refine (MonoidHom.noncommPiCoprod_mulSingle (ϕ := fun i => powersHom _ (op k ℓ T i)) i
    (Multiplicative.ofAdd 1)).trans (pow_one _)

/-- The change commutes with coefficients commuting with the matrix. -/
theorem change_coeffMul {c : E} (hc : ∀ i j, Commute c (T i j)) :
    change k ℓ T hT * coeffMul k N c = coeffMul k N c * change k ℓ T hT := by
  refine Finsupp.lhom_ext fun m e => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, coeffMul_single, change_single, change_single,
    ← coeffMul_single (k := k), ← Module.End.mul_apply, ← Module.End.mul_apply]
  refine DFunLike.congr_fun (Commute.eq ?_) _
  exact (Finset.noncommProd_commute _ _ _ _ fun a _ => (commute_coeffMul_op hc a).pow_right _).symm

variable (hT' : ∀ a b i j, Commute (T' a b) (T' i j))
  (hTT' : ∀ a b i j, Commute (T a b) (T' i j))

include hTT' in
/-- The change of `T'` carries the operator of `T` to the shift, if `T' T = 1`. -/
theorem change_op (hℓ : ℓ ≠ 0) (h : T' * T = 1) (i : Fin N) :
    change k ℓ T' hT' * op k ℓ T i = shift k E ℓ i * change k ℓ T' hT' := by
  have key : ∑ a, coeffMul k N (T a i) * op k ℓ T' a = shift k E ℓ i := by
    simp only [op, Finset.mul_sum, ← mul_assoc, ← coeffMul_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← coeffMul_sum, (hTT' _ i _ _).eq, ← Matrix.mul_apply, h]
    refine Finsupp.lhom_ext fun m e => ?_
    simp only [Module.End.mul_apply, LinearMap.sum_apply, shift_single, coeffMul_single,
      Matrix.one_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single i (fun a _ ha => by simp [ha]) (by simp), if_pos rfl]
  rw [← key, op, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, change_coeffMul hT' fun b c => hTT' a i b c, mul_assoc, change_shift hT' hℓ,
    mul_assoc]

include hTT' in
/-- The changes of mutually inverse matrices are inverse. -/
theorem change_change (hℓ : ℓ ≠ 0) (h : T' * T = 1) (x : (Fin N → ℕ) →₀ E) :
    change k ℓ T' hT' (change k ℓ T hT x) = x := by
  suffices ∀ (n : ℕ) (m : Fin N → ℕ) (e : E), ∑ i, m i = n →
      change k ℓ T' hT' (change k ℓ T hT (Finsupp.single m e)) = Finsupp.single m e by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single m e => exact this _ m e rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m e hm
    by_cases hlt : ∀ i, m i < ℓ
    · rw [change_single_of_lt hT hlt, change_single_of_lt hT' hlt]
    obtain ⟨i, hi⟩ := not_forall.1 hlt
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + Pi.single i ℓ := ⟨m - Pi.single i ℓ, funext fun a => by
      rcases eq_or_ne a i with rfl | h <;> (simp [*]; try omega)⟩
    rw [← shift_single (k := k), ← Module.End.mul_apply (f := change k ℓ T hT),
      change_shift hT hℓ, Module.End.mul_apply, ← Module.End.mul_apply (f := change k ℓ T' hT'),
      change_op hT' hTT' hℓ h, Module.End.mul_apply, ih _ ?_ m' e rfl]
    simp [Finset.sum_add_distrib] at hm
    omega

/-- The sum of the images of the shifts at the places in `B`. -/
theorem iSup_range_shift (B : Finset (Fin N)) :
    ⨆ b ∈ B, LinearMap.range (shift k E ℓ b) =
      Finsupp.supported E k {m : Fin N → ℕ | ∃ b ∈ B, ℓ ≤ m b} := by
  refine le_antisymm (iSup₂_le fun b hb => ?_) ?_
  · rintro _ ⟨x, rfl⟩
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | single m e =>
      rw [shift_single]
      exact Finsupp.single_mem_supported k _ ⟨b, hb, by simp⟩
  · intro x hx
    rw [← x.sum_single]
    refine Submodule.sum_mem _ fun m hm => ?_
    obtain ⟨b, hb, hm⟩ := (Finsupp.mem_supported k x).1 hx hm
    refine Submodule.mem_iSup_of_mem b (Submodule.mem_iSup_of_mem hb
      ⟨Finsupp.single (m - Pi.single b ℓ) (x m), ?_⟩)
    rw [shift_single]
    congr 1
    funext a
    rcases eq_or_ne a b with rfl | h <;> simp [*]

include hT hT' hTT' in
/-- **The operators of an invertible matrix form a regular sequence in every order.** -/
theorem mem_of_op_apply_mem (hℓ : ℓ ≠ 0) (h : T' * T = 1) (h' : T * T' = 1) {c : Fin N}
    {B : Finset (Fin N)} (hc : c ∉ B) {x : (Fin N → ℕ) →₀ E}
    (hx : op k ℓ T c x ∈ ⨆ b ∈ B, LinearMap.range (op k ℓ T b)) :
    x ∈ ⨆ b ∈ B, LinearMap.range (op k ℓ T b) := by
  have down : shift k E ℓ c (change k ℓ T' hT' x) ∈ ⨆ b ∈ B, LinearMap.range (shift k E ℓ b) := by
    rw [← Module.End.mul_apply, ← change_op hT' hTT' hℓ h]
    refine (show ⨆ b ∈ B, LinearMap.range (op k ℓ T b) ≤
      (⨆ b ∈ B, LinearMap.range (shift k E ℓ b)).comap (change k ℓ T' hT') from
        iSup₂_le fun b hb => ?_) hx
    rintro _ ⟨y, rfl⟩
    refine Submodule.mem_iSup_of_mem b (Submodule.mem_iSup_of_mem hb
      (LinearMap.mem_range.2 ⟨change k ℓ T' hT' y, ?_⟩))
    rw [← Module.End.mul_apply, ← change_op hT' hTT' hℓ h b, Module.End.mul_apply]
  have hmem : change k ℓ T' hT' x ∈ ⨆ b ∈ B, LinearMap.range (shift k E ℓ b) := by
    rw [iSup_range_shift, Finsupp.mem_supported] at down ⊢
    intro m hm
    have hinj : Function.Injective fun m : Fin N → ℕ => m + Pi.single c ℓ := add_left_injective _
    obtain ⟨b, hb, hmb⟩ := down (show m + Pi.single c ℓ ∈ _ by
      rw [Finset.mem_coe, Finsupp.mem_support_iff] at hm ⊢
      rwa [shift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_apply hinj])
    refine ⟨b, hb, ?_⟩
    rwa [Pi.add_apply, Pi.single_eq_of_ne (by rintro rfl; exact hc hb), add_zero] at hmb
  have e := change_change (k := k) (ℓ := ℓ) hT' hT (fun a b i j => (hTT' i j a b).symm) hℓ h' x
  have hle : ⨆ b ∈ B, LinearMap.range (shift k E ℓ b) ≤
      (⨆ b ∈ B, LinearMap.range (op k ℓ T b)).comap (change k ℓ T hT) := by
    refine iSup₂_le fun b hb => ?_
    rintro _ ⟨y, rfl⟩
    refine Submodule.mem_comap.2 (Submodule.mem_iSup_of_mem b (Submodule.mem_iSup_of_mem hb
      (LinearMap.mem_range.2 ⟨change k ℓ T hT y, ?_⟩)))
    rw [← Module.End.mul_apply, ← change_shift hT hℓ b, Module.End.mul_apply]
  have hmem' := Submodule.mem_comap.1 (hle hmem)
  rwa [e] at hmem'

end ShortProofs.QuiverFinite.ShiftChange

end
