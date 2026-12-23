/-
Cup products of crossed homomorphisms along a word.
-/
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Group

/-!
# The pairing along a word vanishes on representations of a free group

A word in a group has a chain attached to it: one pair (prefix, letter) for a letter and minus
one pair (prefix after the letter, letter) for an inverse letter, the chain of its free
differential. A two-cochain is evaluated on it by `FarTopology.SkeinFloer.wordSum`. On a
coboundary the sum telescopes, and a two-cocycle on a free group is a coboundary. So the sum of
a cocycle along a word with exponent sum zero in every letter vanishes as soon as the word
becomes `1` in a free group. For the cup product of two crossed homomorphisms this says that the
image of the representations of a handlebody is isotropic.

## Main definitions

* `FarTopology.SkeinFloer.wordSum`
* `FarTopology.SkeinFloer.traceCup`

## Main results

* `FarTopology.SkeinFloer.exists_eq_coboundary`
* `FarTopology.SkeinFloer.wordSum_eq_zero_of_freeGroup`
* `FarTopology.SkeinFloer.wordSum_traceCup_eq_zero`
-/

open Matrix

namespace FarTopology.SkeinFloer

variable {Γ A α : Type*} [Group Γ] [AddCommGroup A]

/-- The value of a two-cochain on the chain of a word, read in a group from the prefix `P`. -/
def wordSum (x : α → Γ) (c : Γ → Γ → A) : Γ → List (α × Bool) → A
  | _, [] => 0
  | P, (a, true) :: L => c P (x a) + wordSum x c (P * x a) L
  | P, (a, false) :: L => -c (P * (x a)⁻¹) (x a) + wordSum x c (P * (x a)⁻¹) L

/-- The sum of an additive invariant of the letters over a word, an inverse letter counted
negatively. -/
def letterSum (h : α → A) : List (α × Bool) → A
  | [] => 0
  | (a, true) :: L => h a + letterSum h L
  | (a, false) :: L => -h a + letterSum h L

/-- The letter sum is the value at the word of the homomorphism extending the function on the
letters. -/
theorem letterSum_eq (h : α → A) (L : List (α × Bool)) :
    letterSum h L = (FreeGroup.lift (fun a => Multiplicative.ofAdd (h a))
      (FreeGroup.mk L)).toAdd := by
  induction L with
  | nil => simp [letterSum, ← FreeGroup.one_eq_mk]
  | cons p L ih =>
    obtain ⟨a, _ | _⟩ := p <;>
      simp [letterSum, ih, FreeGroup.lift_mk, List.map_cons, List.prod_cons]

/-- A word that dies in the abelianisation of the free group has letter sum zero. -/
theorem letterSum_eq_zero {L : List (α × Bool)}
    (hL : FreeGroup.mk L ∈ commutator (FreeGroup α)) (h : α → A) : letterSum h L = 0 := by
  rw [letterSum_eq, Abelianization.commutator_subset_ker _ hL, toAdd_one]

/-- The word sum of a coboundary telescopes. -/
theorem wordSum_coboundary (x : α → Γ) (H : Γ → A) (P : Γ) (L : List (α × Bool)) :
    wordSum x (fun g h => H (g * h) - H g - H h) P L =
      H (P * FreeGroup.lift x (FreeGroup.mk L)) - H P - letterSum (fun a => H (x a)) L := by
  induction L generalizing P with
  | nil => simp [wordSum, letterSum, ← FreeGroup.one_eq_mk]
  | cons p L ih =>
    obtain ⟨a, _ | _⟩ := p <;>
      simp only [wordSum, letterSum, ih, FreeGroup.lift_mk, List.map_cons, List.prod_cons,
        cond_true, cond_false, mul_assoc, inv_mul_cancel, mul_one] <;> abel

/-- **A two-cocycle on a free group is a coboundary.** -/
theorem exists_eq_coboundary {β : Type*} (c : FreeGroup β → FreeGroup β → A)
    (hc : ∀ g h k, c g h + c (g * h) k = c g (h * k) + c h k) :
    ∃ H : FreeGroup β → A, ∀ g h, c g h = H (g * h) - H g - H h := by
  -- the permutations by which the central extension acts on itself
  let perm : FreeGroup β → Equiv.Perm (A × FreeGroup β) := fun g =>
    { toFun := fun p => (p.1 + c g p.2, g * p.2)
      invFun := fun p => (p.1 - c g (g⁻¹ * p.2), g⁻¹ * p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  let ψ : FreeGroup β →* Equiv.Perm (A × FreeGroup β) := FreeGroup.lift fun b => perm (.of b)
  have hψ : ∀ g, ∃ a, ∀ p : A × FreeGroup β, ψ g p = (p.1 + a + c g p.2, g * p.2) := by
    intro g
    induction g using FreeGroup.induction_on with
    | C1 =>
      refine ⟨-c 1 1, fun p => ?_⟩
      have h := hc 1 1 p.2
      simp only [one_mul, add_left_inj] at h
      simp [h]
    | of b => exact ⟨0, fun p => by simp [ψ, perm]⟩
    | inv_of b _ =>
      refine ⟨-c (.of b) (.of b)⁻¹ - c 1 1, fun p => ?_⟩
      simp only [ψ, map_inv, FreeGroup.lift_apply_of]
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
      have h := hc (.of b) (.of b)⁻¹ p.2
      have h' := hc 1 1 p.2
      simp only [mul_inv_cancel] at h
      simp only [one_mul, add_left_inj] at h'
      simp only [perm, Equiv.coe_fn_mk]
      ext
      · rw [← h'] at h
        change p.1 = p.1 + _ + _ + _
        linear_combination (norm := abel) h
      · change p.2 = _ * (_ * p.2)
        rw [mul_inv_cancel_left]
    | mul g h hg hh =>
      obtain ⟨a, ha⟩ := hg
      obtain ⟨b, hb⟩ := hh
      refine ⟨a + b + c g h, fun p => ?_⟩
      rw [map_mul, Equiv.Perm.mul_apply, hb, ha]
      ext
      · change p.1 + b + c h p.2 + a + c g (h * p.2) = p.1 + (a + b + c g h) + c (g * h) p.2
        rw [eq_sub_of_add_eq' (hc g h p.2)]
        abel
      · simp [mul_assoc]
  refine ⟨fun g => (ψ g (0, 1)).1 - c 1 1, fun g h => ?_⟩
  obtain ⟨a, ha⟩ := hψ g
  have e : ψ (g * h) (0, 1) = ψ g (ψ h (0, 1)) := by rw [map_mul, Equiv.Perm.mul_apply]
  obtain ⟨b, hb⟩ := hψ h
  have hg1 := hc g 1 1
  simp only [mul_one] at hg1
  simp only [e, hb, ha, mul_one, zero_add]
  linear_combination (norm := abel) hg1

/-- **Vanishing along a word that becomes trivial in a free group.** A cocycle on a free group
sums to zero along a word that lies in the commutator subgroup and maps to `1`. -/
theorem wordSum_eq_zero_of_freeGroup {β : Type*} (x : α → FreeGroup β)
    {c : FreeGroup β → FreeGroup β → A}
    (hc : ∀ g h k, c g h + c (g * h) k = c g (h * k) + c h k) {L : List (α × Bool)}
    (hL : FreeGroup.mk L ∈ commutator (FreeGroup α))
    (hx : FreeGroup.lift x (FreeGroup.mk L) = 1) : wordSum x c 1 L = 0 := by
  obtain ⟨H, hH⟩ := exists_eq_coboundary c hc
  rw [show c = fun g h => H (g * h) - H g - H h from funext₂ hH, wordSum_coboundary,
    letterSum_eq_zero hL, hx, mul_one, sub_self, sub_zero]

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- The cup product of two crossed homomorphisms for the adjoint action, by the trace form. -/
def traceCup (ρ : Γ →* SpecialLinearGroup n R) (u v : Γ → Matrix n n R) (g h : Γ) : R :=
  (u g * ((ρ g).1 * v h * (ρ g)⁻¹.1)).trace

/-- The cup product of crossed homomorphisms is a two-cocycle. -/
theorem traceCup_cocycle {ρ : Γ →* SpecialLinearGroup n R} {u v : Γ → Matrix n n R}
    (hu : ∀ g h, u (g * h) = u g + (ρ g).1 * u h * (ρ g)⁻¹.1)
    (hv : ∀ g h, v (g * h) = v g + (ρ g).1 * v h * (ρ g)⁻¹.1) (g h k : Γ) :
    traceCup ρ u v g h + traceCup ρ u v (g * h) k =
      traceCup ρ u v g (h * k) + traceCup ρ u v h k := by
  have hconj : ∀ (P : SpecialLinearGroup n R) (X Y : Matrix n n R),
      (P.1 * X * (P⁻¹).1 * (P.1 * Y * (P⁻¹).1)).trace = (X * Y).trace := by
    intro P X Y
    have hP : (P⁻¹).1 * P.1 = 1 := by
      rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one]
    rw [show P.1 * X * (P⁻¹).1 * (P.1 * Y * (P⁻¹).1) = P.1 * (X * Y) * (P⁻¹).1 by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (P⁻¹).1 P.1, hP, Matrix.one_mul],
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP, Matrix.one_mul]
  have hgh : (ρ (g * h)).1 * v k * (ρ (g * h))⁻¹.1 =
      (ρ g).1 * ((ρ h).1 * v k * (ρ h)⁻¹.1) * (ρ g)⁻¹.1 := by
    simp only [map_mul, _root_.mul_inv_rev, SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
  simp only [traceCup, hu, hv, hgh, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, hconj]
  abel

/-- **Isotropy.** For a representation of a free group and two crossed homomorphisms on it, the
cup product vanishes along every word of exponent sum zero that becomes trivial in the free
group. Thus the pairing along the relator vanishes on a handlebody. -/
theorem wordSum_traceCup_eq_zero {β : Type*} (x : α → FreeGroup β)
    {ρ : FreeGroup β →* SpecialLinearGroup n R} {u v : FreeGroup β → Matrix n n R}
    (hu : ∀ g h, u (g * h) = u g + (ρ g).1 * u h * (ρ g)⁻¹.1)
    (hv : ∀ g h, v (g * h) = v g + (ρ g).1 * v h * (ρ g)⁻¹.1) {L : List (α × Bool)}
    (hL : FreeGroup.mk L ∈ commutator (FreeGroup α))
    (hx : FreeGroup.lift x (FreeGroup.mk L) = 1) : wordSum x (traceCup ρ u v) 1 L = 0 :=
  wordSum_eq_zero_of_freeGroup x (traceCup_cocycle hu hv) hL hx

end FarTopology.SkeinFloer
