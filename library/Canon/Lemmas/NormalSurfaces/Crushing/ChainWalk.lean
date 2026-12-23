/-
Chains that meet no surviving tetrahedron.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.Chains
import Canon.Lemmas.NormalSurfaces.Crushing.CrushSigns
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Closed chains

On finitely many tetrahedra the step along the chains is a permutation, and so is the step
together with its relabelling.  A chain which meets no surviving tetrahedron closes up after some
steps with a relabelling, even for a gluing with signs, and does not pass its tetrahedra backwards.

## Main definitions and results

* `NormalSurfaces.chainShift`, `NormalSurfaces.chainWalk`, `NormalSurfaces.IsClosedChain`.
* `NormalSurfaces.chainWalk_add_mul`: what repeats after a turn.
* `NormalSurfaces.IsClosedChain.shift_ne_turn`: a closed chain runs one way.
* `NormalSurfaces.IsClosedChain.exists_turn_perm`: the relabelling of a turn is even.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv

namespace NormalSurfaces

variable {τ : Type} [Finite τ] (g : TetrahedralGluing τ) (q : τ → Option (Fin 3))

/-- The step along the chains as a permutation of the faces. -/
noncomputable def chainShift : Perm (τ × Fin 4) :=
  Equiv.ofBijective (chainStep g q) (Finite.injective_iff_bijective.1 (chainStep_injective g q))

/-- The step with its relabelling. -/
noncomputable def walkShift : Perm ((τ × Fin 4) × Perm (Fin 4)) :=
  Equiv.ofBijective (fun z => (chainStep g q z.1, stepMap g q z.1 * z.2))
    (Finite.injective_iff_bijective.1 fun z z' h => by
      have h1 := chainStep_injective g q (congrArg Prod.fst h)
      have h2 := congrArg Prod.snd h
      simp only [h1] at h2
      exact Prod.ext h1 (mul_left_cancel h2))

/-- The face number `m` of the chain from `p`, with the relabelling from `p`. -/
noncomputable def chainWalk (p : τ × Fin 4) (m : ℤ) : (τ × Fin 4) × Perm (Fin 4) :=
  (walkShift g q ^ m) (p, 1)

/-- The chain through the face meets no surviving tetrahedron. -/
def IsClosedChain (p : τ × Fin 4) : Prop := ∀ m : ℤ, q ((chainShift g q ^ m) p).1 ≠ none

/-- The length of the chain through a face until it repeats. -/
noncomputable def chainPeriod (p : τ × Fin 4) : ℕ := Function.minimalPeriod (chainStep g q) p

variable {g q}

/-- The permutation of the faces is the step along the chains. -/
theorem chainShift_apply (p : τ × Fin 4) : chainShift g q p = chainStep g q p := rfl

/-- One step of the walk moves the face and composes the relabelling. -/
theorem walkShift_apply (z : (τ × Fin 4) × Perm (Fin 4)) :
    walkShift g q z = (chainStep g q z.1, stepMap g q z.1 * z.2) := rfl

/-- The faces of the walk follow the step; relabellings on the right go along. -/
theorem zpow_walkShift {p₀ : Fin 4} : ∀ (m : ℤ) (F : τ × Fin 4) (ρ σ : Perm (Fin 4)),
    ((walkShift g q ^ m) (F, ρ)).1 = (chainShift g q ^ m) F ∧
      (walkShift g q ^ m) (F, ρ * σ) =
        (((walkShift g q ^ m) (F, ρ)).1, ((walkShift g q ^ m) (F, ρ)).2 * σ) ∧
      (ρ p₀ = F.2 → ((walkShift g q ^ m) (F, ρ)).2 p₀ = ((walkShift g q ^ m) (F, ρ)).1.2) := by
  intro m
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih =>
    intro F ρ σ
    obtain ⟨h1, h2, h3⟩ := ih F ρ σ
    rw [add_comm, zpow_add, zpow_one, zpow_add, zpow_one]
    simp only [Perm.mul_apply, walkShift_apply, h1, h2, chainShift_apply, mul_assoc, true_and]
    intro h
    rw [h3 h, ← h1]
    exact stepMap_self g q _
  | pred m ih =>
    intro F ρ σ
    obtain ⟨h1, h2, h3⟩ := ih F ρ σ
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, zpow_add, zpow_neg_one]
    simp only [Perm.mul_apply]
    set u := (walkShift g q)⁻¹ ((walkShift g q ^ (-(m : ℤ))) (F, ρ)) with hu
    have hu' : walkShift g q u = (walkShift g q ^ (-(m : ℤ))) (F, ρ) := by
      rw [hu, Perm.inv_def, apply_symm_apply]
    rw [walkShift_apply] at hu'
    refine ⟨?_, ?_, fun h => ?_⟩
    · rw [Perm.inv_def, eq_symm_apply, chainShift_apply]
      exact (congrArg Prod.fst hu').trans h1
    · rw [h2, Perm.inv_def, symm_apply_eq, walkShift_apply, ← hu', mul_assoc]
    · have h' := h3 h
      rw [← hu', Perm.mul_apply, ← stepMap_self g q u.1] at h'
      exact (stepMap g q u.1).injective h'

/-- The faces of the walk. -/
theorem chainWalk_fst (p : τ × Fin 4) (m : ℤ) :
    (chainWalk g q p m).1 = (chainShift g q ^ m) p :=
  (zpow_walkShift (p₀ := p.2) m p 1 1).1

/-- The relabelling carries the first face to the face of the step. -/
theorem chainWalk_apply (p : τ × Fin 4) (m : ℤ) :
    (chainWalk g q p m).2 p.2 = ((chainShift g q ^ m) p).2 :=
  ((zpow_walkShift (p₀ := p.2) m p 1 1).2.2 rfl).trans (by rw [← chainWalk_fst]; rfl)

/-- The next place of the walk is one step further. -/
theorem chainWalk_succ (p : τ × Fin 4) (m : ℤ) :
    chainWalk g q p (m + 1) = (chainStep g q (chainWalk g q p m).1,
      stepMap g q (chainWalk g q p m).1 * (chainWalk g q p m).2) := by
  rw [chainWalk, add_comm, zpow_add, zpow_one, Perm.mul_apply]
  rfl

/-- Forward, the walk is the iterated step with its relabelling. -/
theorem chainWalk_natCast (p : τ × Fin 4) : ∀ m : ℕ,
    chainWalk g q p m = ((chainStep g q)^[m] p, iterMap g q m p)
  | 0 => by simp [chainWalk, iterMap]
  | m + 1 => by
    rw [Nat.cast_succ, chainWalk_succ, chainWalk_natCast p m, iterMap_add g q m 1 p,
      Function.iterate_succ_apply']
    simp [iterMap]

/-- The length of a chain is positive. -/
theorem chainPeriod_pos (p : τ × Fin 4) : 0 < chainPeriod g q p :=
  Function.minimalPeriod_pos_of_mem_periodicPts ((chainStep_injective g q).mem_periodicPts _)

/-- Faces of one chain are equal exactly a number of turns apart. -/
theorem chainShift_zpow_eq_iff (p : τ × Fin 4) {m m' : ℤ} :
    (chainShift g q ^ m) p = (chainShift g q ^ m') p ↔ (chainPeriod g q p : ℤ) ∣ m' - m := by
  rw [← sub_add_cancel m' m, add_sub_cancel_right, add_comm, zpow_add, Perm.mul_apply,
    (chainShift g q ^ m).injective.eq_iff]
  exact eq_comm.trans (MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := chainShift g q) (b := p))

/-- After whole turns the faces repeat, and the relabellings by that of a turn. -/
theorem chainWalk_add_mul (p : τ × Fin 4) (m k : ℤ) :
    chainWalk g q p (m + k * chainPeriod g q p) = ((chainWalk g q p m).1,
      (chainWalk g q p m).2 * iterMap g q (chainPeriod g q p) p ^ k) := by
  set n := chainPeriod g q p
  set R := iterMap g q n p
  have hn : chainWalk g q p n = (p, R) := by
    rw [chainWalk_natCast]
    exact Prod.ext (Function.iterate_minimalPeriod) rfl
  have hstep : ∀ m : ℤ, chainWalk g q p (m + n) =
      ((chainWalk g q p m).1, (chainWalk g q p m).2 * R) := fun m => by
    rw [chainWalk, zpow_add, Perm.mul_apply]
    rw [show (walkShift g q ^ (n : ℤ)) (p, 1) = (p, (1 : Perm (Fin 4)) * R) by
      rw [one_mul]; exact hn]
    exact (zpow_walkShift (p₀ := p.2) m p 1 R).2.1
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show m + ((k : ℤ) + 1) * n = (m + k * n) + n by ring, hstep, ih, zpow_add_one, mul_assoc]
  | pred k ih =>
    have h := hstep (m + (-(k : ℤ) - 1) * n)
    rw [show m + (-(k : ℤ) - 1) * n + n = m + -(k : ℤ) * n by ring, ih] at h
    refine Prod.ext (congrArg Prod.fst h).symm ?_
    have h2 := congrArg Prod.snd h
    simp only at h2
    rw [zpow_sub_one, ← mul_assoc, h2, mul_inv_cancel_right]

/-- Turning reverses the step. -/
theorem zpow_chainTurn (m : ℤ) (p : τ × Fin 4) :
    (chainShift g q ^ m) (chainTurn q p) = chainTurn q ((chainShift g q ^ (-m)) p) := by
  have one : ∀ G, chainShift g q (chainTurn q (chainShift g q G)) = chainTurn q G := fun G =>
    chainStep_iterate_reverse g q 1 G
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, ih,
      show (-(m : ℤ)) = 1 + -(1 + (m : ℤ)) by ring, zpow_add, zpow_one, Perm.mul_apply, one]
  | pred m ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Perm.mul_apply, ih, Perm.inv_def,
      symm_apply_eq]
    rw [show -(-1 + -(m : ℤ)) = 1 + (m : ℤ) by ring, neg_neg, zpow_add, zpow_one, Perm.mul_apply,
      one]

variable {p : τ × Fin 4}

/-- Every face on a closed chain starts a closed chain. -/
theorem IsClosedChain.zpow (h : IsClosedChain g q p) (m : ℤ) :
    IsClosedChain g q ((chainShift g q ^ m) p) := fun k => by
  rw [← Perm.mul_apply, ← zpow_add]
  exact h _

/-- The turn of a face on a closed chain starts a closed chain. -/
theorem IsClosedChain.turn (h : IsClosedChain g q p) : IsClosedChain g q (chainTurn q p) :=
  fun m => by rw [zpow_chainTurn]; exact h (-m)

/-- **A closed chain does not run back.** -/
theorem IsClosedChain.shift_ne_turn (h : IsClosedChain g q p) (a b : ℤ) :
    (chainShift g q ^ a) p ≠ chainTurn q ((chainShift g q ^ b) p) := by
  intro he
  obtain ⟨i, hi | hi⟩ := Int.even_or_odd' (a - b)
  · have h1 : (chainShift g q ^ (b + i)) p = chainTurn q ((chainShift g q ^ (b + i)) p) := by
      have e := congrArg (chainShift g q ^ (-i)) he
      rw [← Perm.mul_apply, ← zpow_add, zpow_chainTurn, ← Perm.mul_apply, ← zpow_add, neg_neg,
        show -i + a = b + i by omega, show i + b = b + i by omega] at e
      exact e
    exact h (b + i) ((chainTurn_eq_self q).1 h1.symm)
  · have h1 : (chainShift g q ^ (b + i + 1)) p = chainTurn q ((chainShift g q ^ (b + i)) p) := by
      have e := congrArg (chainShift g q ^ (-i)) he
      rw [← Perm.mul_apply, ← zpow_add, zpow_chainTurn, ← Perm.mul_apply, ← zpow_add, neg_neg,
        show -i + a = b + i + 1 by omega, show i + b = b + i by omega] at e
      exact e
    rw [show b + i + 1 = 1 + (b + i) by ring, zpow_add, zpow_one, Perm.mul_apply,
      chainShift_apply, chainStep] at h1
    exact g.partner_ne _ h1

/-- The faces on the chains between survivors lie on no closed chain. -/
theorem not_isClosedChain_chainFace (f : Survivor q × Fin 4) {j : ℕ} (hj : j ≤ chainLength g f) :
    ¬IsClosedChain g q (chainFace g f j) := fun h => by
  refine h ((chainLength g f - j : ℕ) : ℤ) ?_
  rw [zpow_natCast, show ((chainShift g q ^ (chainLength g f - j)) (chainFace g f j)) =
    (chainStep g q)^[chainLength g f - j] (chainFace g f j) by
      rw [← Perm.iterate_eq_pow]; rfl, chainFace, ← Function.iterate_add_apply,
    Nat.sub_add_cancel hj]
  exact Nat.find_spec (exists_chainEnd g f)

/-- A deleted face off the closed chains lies, it or its turn, on the chain of an owner. -/
theorem exists_owner_of_not_closed (hp : q p.1 ≠ none) (h : ¬IsClosedChain g q p) :
    ∃ f : Survivor q × Fin 4, IsOwner g f ∧ ∃ j < chainLength g f,
      chainFace g f j = p ∨ chainFace g f j = chainTurn q p := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, q ((chainShift g q ^ m) p).1 = none := by
    simpa [IsClosedChain] using h
  obtain ⟨i, -, hi⟩ := Perm.SameCycle.exists_pow_eq'
    (show (chainShift g q).SameCycle p ((chainShift g q ^ m) p) from ⟨m, rfl⟩)
  refine exists_owner_of_reaches hp (i := i) ?_
  rw [← hi, ← Perm.iterate_eq_pow] at hm
  exact hm

/-- **The relabelling of a turn fixes the face and, with signs, is even.** -/
theorem IsClosedChain.exists_turn_perm (h : IsClosedChain g q p) {μ : τ → ZMod 2}
    (hμ : IsSigning g μ) :
    ∃ π : Perm (Fin 3), Perm.sign π = 1 ∧ ∀ (k : ℤ) (a : Fin 3),
      (iterMap g q (chainPeriod g q p) p ^ k) (p.2.succAbove a) =
        p.2.succAbove ((π ^ k) a) := by
  set n := chainPeriod g q p
  set R := iterMap g q n p
  have hper : (chainStep g q)^[n] p = p := Function.iterate_minimalPeriod
  have hfix : R p.2 = p.2 := by rw [iterMap_self, hper]
  have hsign : Perm.sign R = 1 := by
    have hs := hμ.sign_iterate n p fun j _ => by
      have := h (j : ℤ)
      rwa [zpow_natCast, ← Perm.iterate_eq_pow] at this
    rw [hper] at hs
    have h0 : signBit R = 0 := add_left_cancel ((add_zero _).trans hs).symm
    by_contra hne
    rw [signBit, if_neg hne] at h0
    exact one_ne_zero h0
  have hiff : ∀ x, R x ≠ p.2 ↔ x ≠ p.2 := fun x => by
    conv_lhs => rw [← hfix]
    exact R.injective.ne_iff
  let e := finSuccAboveEquiv p.2
  let π : Perm (Fin 3) := e.symm.permCongr (R.subtypePerm hiff)
  refine ⟨π, ?_, fun k a => ?_⟩
  · rw [Perm.sign_permCongr, ← Perm.sign_ofSubtype, ← hsign]
    exact congrArg _ (Perm.ofSubtype_subtypePerm hiff fun x hx hx' => hx (by rw [hx', hfix]))
  · have one : ∀ a, R (p.2.succAbove a) = p.2.succAbove (π a) := fun a => by
      have h := congrArg Subtype.val (e.apply_symm_apply (R.subtypePerm hiff (e a)))
      simp only [π, Equiv.permCongr_apply, Equiv.symm_symm]
      exact h.symm
    induction k using Int.induction_on generalizing a with
    | zero => simp
    | succ k ih =>
      rw [zpow_add_one, zpow_add_one, Perm.mul_apply, Perm.mul_apply, one, ih]
    | pred k ih =>
      rw [zpow_sub_one, zpow_sub_one, Perm.mul_apply, Perm.mul_apply, ← ih]
      congr 1
      rw [Perm.inv_def, symm_apply_eq, one, Perm.inv_def, apply_symm_apply]

end NormalSurfaces
