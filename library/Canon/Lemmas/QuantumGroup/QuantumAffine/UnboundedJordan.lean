/-
An infinite-rank module at `q = 1` with Jordan blocks of unbounded size.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalJet
import Canon.Lemmas.QuantumGroup.QuantumAffine.Trivial
import Mathlib.RingTheory.AdjoinRoot

/-!
# Jordan blocks of unbounded size

Over the Cartan datum with nodes `ℕ` and no edges, at `q = 1`, the ring `∏ᵢ ℂ[t] / (t ^ (i + 1))`
is a module on which `k_i` multiplies by `1 + t_i` and every `x` and `h` acts as zero.  Each `k_i`
is unipotent, with no bound on the orders that is uniform in `i`.

## Main definitions

* `QuantumAffine.UnboundedJordan.rep`: the representation.
-/

open Polynomial

namespace QuantumGroup.QuantumAffine.UnboundedJordan

/-- The Cartan datum with nodes `ℕ` and no edges. -/
def datum : CartanDatum ℕ where
  cartan i j := if i = j then 2 else 0
  d _ := 1
  cartan_diag i := if_pos rfl
  cartan_nonpos i j h := le_of_eq (if_neg h)
  d_pos _ := Nat.one_pos
  symm i j := by rcases eq_or_ne i j with rfl | h <;> simp [*, Ne.symm]

/-- The ring `∏ᵢ ℂ[t] / (t ^ (i + 1))`. -/
abbrev Blocks : Type :=
  (i : ℕ) → AdjoinRoot ((X : ℂ[X]) ^ (i + 1))

/-- The element `t` of the block `i`. -/
noncomputable def shift (i : ℕ) : Blocks :=
  Pi.single i (AdjoinRoot.root _)

/-- The element `t` of the block `i` has the `i + 1`-st power zero. -/
theorem shift_pow_succ (i : ℕ) : shift i ^ (i + 1) = 0 := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · have := AdjoinRoot.eval₂_root ((X : ℂ[X]) ^ (j + 1))
    simpa [shift] using this
  · simp [shift, h]

/-- The element `t` of the block `i` has the `i`-th power nonzero. -/
theorem shift_pow_ne_zero (i : ℕ) : shift i ^ i ≠ 0 := by
  intro h
  have h' := congrFun h i
  simp only [shift, Pi.pow_apply, Pi.single_eq_same, Pi.zero_apply, ← AdjoinRoot.mk_X,
    ← map_pow, AdjoinRoot.mk_eq_zero] at h'
  have := (pow_dvd_pow_iff (X_ne_zero (R := ℂ)) not_isUnit_X).1 h'
  omega

/-- The unit `1 + t` of the block `i`. -/
noncomputable def unipotent (i : ℕ) : Blocksˣ :=
  (IsNilpotent.isUnit_one_add ⟨i + 1, shift_pow_succ i⟩).unit

/-- The values on the generators. -/
noncomputable def gen : Gen ℕ → Blocks
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl (s, i))) => ((unipotent i ^ (s : ℤ) : Blocksˣ) : Blocks)
  | .inr (.inr (.inr _)) => 1

/-- The central powers act by `1`. -/
theorem lift_gen_freeCPow (n : ℤ) : FreeAlgebra.lift ℂ gen (freeCPow n) = 1 := by
  unfold freeCPow freeC
  split <;> simp [gen]

/-- The mode `φ^±_{i,n}` acts as `k_i^{±1}` for `n = 0` and as zero otherwise. -/
theorem lift_gen_freePhi (q : ℂˣ) (s : ℤˣ) (i : ℕ) (n : ℤ) :
    FreeAlgebra.lift ℂ gen (freePhi datum q s i n) =
      if n = 0 then ((unipotent i ^ (s : ℤ) : Blocksˣ) : Blocks) else 0 := by
  rw [freePhi]
  split
  · next h =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [expCoeff_zero, freeK, gen]
    · rw [if_neg hn, map_mul, map_expCoeff]
      have hz : ∀ (a : ℕ → Blocks) (N : ℕ), N ≠ 0 → (∀ m, a m = 0) → expCoeff a N = 0 := by
        intro a N hN ha
        refine Finset.sum_eq_zero fun l _ => ?_
        have : (PowerSeries.mk fun m => if m = 0 then 0 else a m) = 0 := by ext m; simp [ha]
        rw [this]
        rcases l with _ | l <;> simp [hN]
      rw [hz _ _ (by rcases Int.units_eq_one_or s with rfl | rfl <;> simp at h ⊢ <;> omega)
        (fun m => by split <;> simp [freeH, gen]), mul_zero]
  · next h =>
    rw [map_zero, if_neg]
    rintro rfl
    simp at h

/-- The algebra map of the values on the generators, at `q = 1`. -/
noncomputable def hom : QuantumAffine datum 1 →ₐ[ℂ] Blocks :=
  QuantumAffine.lift gen (by
    rintro u w (⟨s, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
      ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
      ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
      ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩)
    · simp [freeC, gen]
    · simp [mul_comm]
    · rcases Int.units_eq_one_or s with rfl | rfl <;> simp [freeK, gen]
    · simp [mul_comm]
    · simp [mul_comm]
    · simp [freeX, gen]
    · split <;> simp [freeH, gen, lift_gen_freeCPow]
    · simp [freeH, freeX, gen]
    · simp [freeX, gen]
    · simp [freeX, gen, qPow]
    · simp [freeX, gen]
    · simp [freeSerre, freeX, gen])

/-- The representation by multiplication. -/
noncomputable def rep : QuantumAffine datum 1 →ₐ[ℂ] Module.End ℂ Blocks :=
  (Algebra.lmul ℂ Blocks).comp hom

/-- The mode `φ^±_{i,±n}` on the representation. -/
theorem rep_phi (s : ℤˣ) (i n : ℕ) (b : Blocks) :
    rep (phi datum 1 s i ((s : ℤ) * n)) b =
      (if n = 0 then ((unipotent i ^ (s : ℤ) : Blocksˣ) : Blocks) else 0) * b := by
  simp [rep, hom, phi, lift_gen_freePhi, s.ne_zero]

end QuantumGroup.QuantumAffine.UnboundedJordan
