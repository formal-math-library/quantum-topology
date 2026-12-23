import Canon.Other.Proofs.FactorizationHomology.DiscEmbedding
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Standard configurations and motions of discs

Splitting and forgetting the first disc, renumbering the discs, and the motions of small discs
that carry associativity, the units, the braiding and the twist.
-/

open Topology
open scoped unitInterval Real

noncomputable section

namespace Canon

/-- A permutation of `r` numbers as one of `r + 1` numbers fixing the first. -/
def fixFirst {r : ℕ} (τ : Equiv.Perm (Fin r)) : Equiv.Perm (Fin (r + 1)) where
  toFun := Fin.cases 0 fun i => (τ i).succ
  invFun := Fin.cases 0 fun i => (τ.symm i).succ
  left_inv i := by induction i using Fin.cases <;> simp
  right_inv i := by induction i using Fin.cases <;> simp

@[simp] theorem fixFirst_zero {r : ℕ} (τ : Equiv.Perm (Fin r)) : fixFirst τ 0 = 0 := rfl

@[simp] theorem fixFirst_succ {r : ℕ} (τ : Equiv.Perm (Fin r)) (i : Fin r) :
    fixFirst τ i.succ = (τ i).succ := by
  simp [fixFirst]

/-- The exchange of the first two numbers. -/
def swapFirst (r : ℕ) : Equiv.Perm (Fin (r + 2)) where
  toFun := Fin.cases (Fin.succ 0) (Fin.cases 0 fun i => i.succ.succ)
  invFun := Fin.cases (Fin.succ 0) (Fin.cases 0 fun i => i.succ.succ)
  left_inv := Fin.cases rfl (Fin.cases rfl fun _ => rfl)
  right_inv := Fin.cases rfl (Fin.cases rfl fun _ => rfl)

/-- The exchange of the first and the third number. -/
def swapOuter (r : ℕ) : Equiv.Perm (Fin (r + 3)) where
  toFun := Fin.cases (Fin.succ (Fin.succ 0)) (Fin.cases (Fin.succ 0)
      (Fin.cases 0 fun i => i.succ.succ.succ))
  invFun := Fin.cases (Fin.succ (Fin.succ 0)) (Fin.cases (Fin.succ 0)
      (Fin.cases 0 fun i => i.succ.succ.succ))
  left_inv := Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))
  right_inv := Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))

/-- The cyclic exchange of the first three numbers which sends `0` to `2`. -/
def rotateThree (r : ℕ) : Equiv.Perm (Fin (r + 3)) where
  toFun := Fin.cases (Fin.succ (Fin.succ 0)) (Fin.cases 0
      (Fin.cases (Fin.succ 0) fun i => i.succ.succ.succ))
  invFun := Fin.cases (Fin.succ 0) (Fin.cases (Fin.succ (Fin.succ 0))
      (Fin.cases 0 fun i => i.succ.succ.succ))
  left_inv := Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))
  right_inv := Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))

/-- The first four numbers in reverse order. -/
def reverseFour (r : ℕ) : Equiv.Perm (Fin (r + 4)) where
  toFun := Fin.cases (Fin.succ (Fin.succ (Fin.succ 0))) (Fin.cases (Fin.succ (Fin.succ 0))
    (Fin.cases (Fin.succ 0) (Fin.cases 0 fun i => i.succ.succ.succ.succ)))
  invFun := Fin.cases (Fin.succ (Fin.succ (Fin.succ 0))) (Fin.cases (Fin.succ (Fin.succ 0))
    (Fin.cases (Fin.succ 0) (Fin.cases 0 fun i => i.succ.succ.succ.succ)))
  left_inv := Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))
  right_inv := Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))

namespace DiscConfiguration

/-- Two discs side by side in the first disc, the first on the left, each of half its radius; the
other discs are whole. -/
def pair (r : ℕ) : DiscConfiguration (r + 2) (r + 1) where
  target := Fin.cons 0 id
  centre := Fin.cons (-1 / 2) (Fin.cons (1 / 2) 0)
  scale := Fin.cons (1 / 2) (Fin.cons (1 / 2) 1)
  scale_ne_zero i := by
    induction i using Fin.cases with
    | zero => norm_num
    | succ i => induction i using Fin.cases <;> norm_num
  inside i := by
    induction i using Fin.cases with
    | zero => norm_num
    | succ i => induction i using Fin.cases <;> norm_num
  separated i j h ht := by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl h
      | succ j =>
        obtain rfl : (0 : Fin (r + 1)) = j := by simpa using ht
        norm_num
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        obtain rfl : i = 0 := by simpa using ht
        norm_num
      | succ j => exact absurd (congrArg Fin.succ (by simpa using ht)) h

/-- All discs but the first. -/
def drop (r : ℕ) : DiscConfiguration r (r + 1) where
  target := Fin.succ
  centre := 0
  scale := 1
  scale_ne_zero _ := by simp
  inside _ := by simp
  separated i j h ht := absurd (Fin.succ_injective _ ht) h

/-- The discs renumbered. -/
def relabel {r : ℕ} (τ : Equiv.Perm (Fin r)) : DiscConfiguration r r where
  target := τ
  centre := 0
  scale := 1
  scale_ne_zero _ := by simp
  inside _ := by simp
  separated i j h ht := absurd (τ.injective ht) h

end DiscConfiguration

namespace DiscMotion

theorem continuous_cons {n : ℕ} {f : I → ℂ} {g : I → Fin n → ℂ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun t => (Fin.cons (f t) (g t) : Fin (n + 1) → ℂ) :=
  continuous_pi fun i => Fin.cases hf (fun i => (continuous_apply i).comp hg) i

theorem assoc_inside (r : ℕ) (t : I) (i : Fin (r + 3)) :
    ‖(Fin.cons ((((t : ℝ) - 3) / 4 : ℝ) : ℂ) (Fin.cons (((2 * (t : ℝ) - 1) / 4 : ℝ) : ℂ)
      (Fin.cons (((2 + (t : ℝ)) / 4 : ℝ) : ℂ) 0)) : Fin (r + 3) → ℂ) i‖ +
      ‖(Fin.cons (((1 + (t : ℝ)) / 4 : ℝ) : ℂ) (Fin.cons ((1 / 4 : ℝ) : ℂ)
      (Fin.cons (((2 - (t : ℝ)) / 4 : ℝ) : ℂ) 1)) : Fin (r + 3) → ℂ) i‖ ≤ 1 := by
  revert i
  have := t.2.1; have := t.2.2
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => ?_)) <;>
    simp only [Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, Pi.one_apply, norm_zero, norm_one,
      zero_add, Complex.norm_real, Real.norm_eq_abs, le_refl]
  · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
  · have : |(2 * (t : ℝ) - 1) / 4| ≤ 1 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_of_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
    linarith
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

theorem assoc_separated (r : ℕ) (t : I) : ∀ i j : Fin (r + 3), i ≠ j →
    (Fin.cons 0 (Fin.cons 0 id) : Fin (r + 3) → Fin (r + 1)) i =
      (Fin.cons 0 (Fin.cons 0 id) : Fin (r + 3) → Fin (r + 1)) j →
    ‖(Fin.cons (((1 + (t : ℝ)) / 4 : ℝ) : ℂ) (Fin.cons ((1 / 4 : ℝ) : ℂ)
      (Fin.cons (((2 - (t : ℝ)) / 4 : ℝ) : ℂ) 1)) : Fin (r + 3) → ℂ) i‖ +
      ‖(Fin.cons (((1 + (t : ℝ)) / 4 : ℝ) : ℂ) (Fin.cons ((1 / 4 : ℝ) : ℂ)
      (Fin.cons (((2 - (t : ℝ)) / 4 : ℝ) : ℂ) 1)) : Fin (r + 3) → ℂ) j‖ ≤
      ‖(Fin.cons ((((t : ℝ) - 3) / 4 : ℝ) : ℂ) (Fin.cons (((2 * (t : ℝ) - 1) / 4 : ℝ) : ℂ)
      (Fin.cons (((2 + (t : ℝ)) / 4 : ℝ) : ℂ) 0)) : Fin (r + 3) → ℂ) i -
        (Fin.cons ((((t : ℝ) - 3) / 4 : ℝ) : ℂ) (Fin.cons (((2 * (t : ℝ) - 1) / 4 : ℝ) : ℂ)
      (Fin.cons (((2 + (t : ℝ)) / 4 : ℝ) : ℂ) 0)) : Fin (r + 3) → ℂ) j‖ := by
  have := t.2.1; have := t.2.2
  have h0 : |(1 + (t : ℝ)) / 4| = (1 + (t : ℝ)) / 4 := abs_of_nonneg (by linarith)
  have h1 : |(1 : ℝ) / 4| = 1 / 4 := abs_of_nonneg (by norm_num)
  have h2 : |(2 - (t : ℝ)) / 4| = (2 - (t : ℝ)) / 4 := abs_of_nonneg (by linarith)
  intro i j
  revert i j
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => ?_)) <;>
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun j => ?_)) <;>
    simp only [Fin.cons_zero, Fin.cons_succ, id_eq, ne_eq, not_true_eq_false,
      IsEmpty.forall_iff, Fin.succ_inj, (Fin.succ_ne_zero _), (Fin.succ_ne_zero _).symm,
      implies_true, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      h0, h1, h2] <;>
    intros <;> first
    | (rename_i h3 h4; exact absurd h4 h3)
    | linarith [le_abs_self (((t : ℝ) - 3) / 4 - (2 * (t : ℝ) - 1) / 4),
        le_abs_self ((2 * (t : ℝ) - 1) / 4 - ((t : ℝ) - 3) / 4),
        le_abs_self (((t : ℝ) - 3) / 4 - (2 + (t : ℝ)) / 4),
        le_abs_self ((2 + (t : ℝ)) / 4 - ((t : ℝ) - 3) / 4),
        le_abs_self ((2 * (t : ℝ) - 1) / 4 - (2 + (t : ℝ)) / 4),
        le_abs_self ((2 + (t : ℝ)) / 4 - (2 * (t : ℝ) - 1) / 4),
        abs_sub_comm (((t : ℝ) - 3) / 4) ((2 * (t : ℝ) - 1) / 4),
        abs_sub_comm (((t : ℝ) - 3) / 4) ((2 + (t : ℝ)) / 4),
        abs_sub_comm ((2 * (t : ℝ) - 1) / 4) ((2 + (t : ℝ)) / 4)]

/-- Three discs in a row moved from the bracketing `(0 1) 2` to `0 (1 2)`. -/
def assoc (r : ℕ) : DiscMotion (r + 3) (r + 1) where
  config t :=
    { target := Fin.cons 0 (Fin.cons 0 id)
      centre := Fin.cons ((((t : ℝ) - 3) / 4 : ℝ) : ℂ) (Fin.cons (((2 * (t : ℝ) - 1) / 4 : ℝ) : ℂ)
        (Fin.cons (((2 + (t : ℝ)) / 4 : ℝ) : ℂ) 0))
      scale := Fin.cons (((1 + (t : ℝ)) / 4 : ℝ) : ℂ) (Fin.cons ((1 / 4 : ℝ) : ℂ)
        (Fin.cons (((2 - (t : ℝ)) / 4 : ℝ) : ℂ) 1))
      scale_ne_zero := by
        have := t.2.1; have := t.2.2
        refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => ?_)) <;>
          simp only [Fin.cons_zero, Fin.cons_succ, Pi.one_apply, ne_eq, Complex.ofReal_eq_zero,
            one_ne_zero, not_false_eq_true] <;> intro h <;> linarith
      inside := assoc_inside r t
      separated := assoc_separated r t }
  target := Fin.cons 0 (Fin.cons 0 id)
  target_eq _ := rfl
  continuous_centre := continuous_cons (by fun_prop)
    (continuous_cons (by fun_prop) (continuous_cons (by fun_prop) continuous_const))
  continuous_scale := continuous_cons (by fun_prop)
    (continuous_cons (by fun_prop) (continuous_cons (by fun_prop) continuous_const))

/-- The first disc grown to a whole disc out of one half, the one with centre `ε / 2`. -/
def grow (r : ℕ) (ε : ℂ) (hε : ‖ε‖ = 1) : DiscMotion (r + 1) (r + 1) where
  config t :=
    { target := id
      centre := Fin.cons (ε * (((1 - (t : ℝ)) / 2 : ℝ) : ℂ)) 0
      scale := Fin.cons (((1 + (t : ℝ)) / 2 : ℝ) : ℂ) 1
      scale_ne_zero := by
        have := t.2.1
        refine Fin.cases ?_ fun i => ?_
        · simp only [Fin.cons_zero, ne_eq, Complex.ofReal_eq_zero]
          intro h; linarith
        · simp
      inside := by
        have := t.2.1; have := t.2.2
        refine Fin.cases ?_ fun i => ?_
        · simp only [Fin.cons_zero, norm_mul, hε, one_mul, Complex.norm_real, Real.norm_eq_abs]
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith
        · simp
      separated := fun i j h ht => absurd ht h }
  target := id
  target_eq _ := rfl
  continuous_centre := continuous_cons (by fun_prop) continuous_const
  continuous_scale := continuous_cons (by fun_prop) continuous_const

theorem halfTurn_inside (r : ℕ) (t : I) (i : Fin (r + 2)) :
    ‖(Fin.cons (-Complex.exp ((π * t : ℝ) * Complex.I) / 2)
      (Fin.cons (Complex.exp ((π * t : ℝ) * Complex.I) / 2) 0) : Fin (r + 2) → ℂ) i‖ +
      ‖(Fin.cons (1 / 2) (Fin.cons (1 / 2) 1) : Fin (r + 2) → ℂ) i‖ ≤ 1 := by
  revert i
  refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_)
  · rw [Fin.cons_zero, Fin.cons_zero, norm_div, norm_neg, Complex.norm_exp_ofReal_mul_I]
    norm_num
  · rw [Fin.cons_succ, Fin.cons_zero, Fin.cons_succ, Fin.cons_zero, norm_div,
      Complex.norm_exp_ofReal_mul_I]
    norm_num
  · simp

theorem halfTurn_separated (r : ℕ) (t : I) : ∀ i j : Fin (r + 2), i ≠ j →
    (Fin.cons 0 id : Fin (r + 2) → Fin (r + 1)) i =
      (Fin.cons 0 id : Fin (r + 2) → Fin (r + 1)) j →
    ‖(Fin.cons (1 / 2) (Fin.cons (1 / 2) 1) : Fin (r + 2) → ℂ) i‖ +
      ‖(Fin.cons (1 / 2) (Fin.cons (1 / 2) 1) : Fin (r + 2) → ℂ) j‖ ≤
      ‖(Fin.cons (-Complex.exp ((π * t : ℝ) * Complex.I) / 2)
      (Fin.cons (Complex.exp ((π * t : ℝ) * Complex.I) / 2) 0) : Fin (r + 2) → ℂ) i -
        (Fin.cons (-Complex.exp ((π * t : ℝ) * Complex.I) / 2)
      (Fin.cons (Complex.exp ((π * t : ℝ) * Complex.I) / 2) 0) : Fin (r + 2) → ℂ) j‖ := by
  intro i j
  revert i j
  have h1 : ‖-Complex.exp ((π * t : ℝ) * Complex.I) / 2 -
      Complex.exp ((π * t : ℝ) * Complex.I) / 2‖ = 1 := by
    rw [← sub_div, ← neg_add', ← two_mul, norm_div, norm_neg, norm_mul,
      Complex.norm_exp_ofReal_mul_I]
    simp
  refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) <;>
    refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_) <;>
    simp only [Fin.cons_zero, Fin.cons_succ, id_eq, ne_eq, not_true_eq_false,
      IsEmpty.forall_iff, Fin.succ_inj, (Fin.succ_ne_zero _), (Fin.succ_ne_zero _).symm,
      implies_true] <;>
    intros <;> first
    | (rename_i h2 h3; exact absurd h3 h2)
    | (rw [h1]; norm_num)
    | (rw [norm_sub_rev, h1]; norm_num)

/-- The two halves of the first disc exchanged by an anticlockwise half turn, without turning
them. -/
def halfTurn (r : ℕ) : DiscMotion (r + 2) (r + 1) where
  config t :=
    { target := Fin.cons 0 id
      centre := Fin.cons (-Complex.exp ((π * t : ℝ) * Complex.I) / 2)
        (Fin.cons (Complex.exp ((π * t : ℝ) * Complex.I) / 2) 0)
      scale := Fin.cons (1 / 2) (Fin.cons (1 / 2) 1)
      scale_ne_zero := Fin.cases (by simp) (Fin.cases (by simp) (by simp))
      inside := halfTurn_inside r t
      separated := halfTurn_separated r t }
  target := Fin.cons 0 id
  target_eq _ := rfl
  continuous_centre := continuous_cons (by fun_prop) (continuous_cons (by fun_prop)
      continuous_const)
  continuous_scale := continuous_const

/-- The first disc turned anticlockwise by a full turn about its centre. -/
def fullTurn (r : ℕ) : DiscMotion (r + 1) (r + 1) where
  config t :=
    { target := id
      centre := 0
      scale := Fin.cons (Complex.exp ((2 * π * t : ℝ) * Complex.I)) 1
      scale_ne_zero := Fin.cases (by simp) (by simp)
      inside := by
        refine Fin.cases ?_ fun i => ?_
        · rw [Fin.cons_zero, Complex.norm_exp_ofReal_mul_I]
          simp
        · simp
      separated := fun i j h ht => absurd ht h }
  target := id
  target_eq _ := rfl
  continuous_centre := continuous_const
  continuous_scale := continuous_cons (by fun_prop) continuous_const

end DiscMotion

section Ends

open DiscConfiguration

universe u

variable {M : Type u} [TopologicalSpace M] {o : SurfaceOrientation M} {r : ℕ}

/-- Embeddings of discs are equal when they agree on each disc. -/
theorem DiscEmbeddings.ext {e e' : DiscEmbeddings o r} (h : ∀ i z, e.1 (i, z) = e'.1 (i, z)) :
    e = e' :=
  Subtype.ext (ContinuousMap.ext fun p => h p.1 p.2)

namespace DiscMotion

theorem assoc_zero (e : DiscEmbeddings o (r + 1)) :
    ((assoc r).config 0).precomp e = (pair (r + 1)).precomp ((pair r).precomp e) := by
  refine DiscEmbeddings.ext fun i z => congrArg e.1 ?_
  refine Prod.ext ?_ (Subtype.ext ?_) <;> revert i <;>
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => ?_)) <;>
    simp only [DiscConfiguration.toFun, DiscMotion.assoc, DiscConfiguration.pair,
      ContinuousMap.coe_mk, Fin.cons_zero, Fin.cons_succ, id_eq, Pi.zero_apply, Pi.one_apply,
      Set.Icc.coe_zero, mul_zero] <;>
    (try push_cast) <;> (try ring)

theorem assoc_one (e : DiscEmbeddings o (r + 1)) :
    ((assoc r).config 1).precomp e =
      (DiscConfiguration.relabel (rotateThree r)).precomp ((pair (r + 1)).precomp
        ((DiscConfiguration.relabel (swapFirst r)).precomp ((pair r).precomp e))) := by
  refine DiscEmbeddings.ext fun i z => congrArg e.1 ?_
  refine Prod.ext ?_ (Subtype.ext ?_) <;> revert i <;>
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => ?_)) <;>
    simp only [DiscConfiguration.toFun, DiscMotion.assoc, DiscConfiguration.pair,
      DiscConfiguration.relabel, rotateThree, swapFirst, Equiv.coe_fn_mk, ContinuousMap.coe_mk,
      Fin.cons_zero, Fin.cons_succ, Fin.cases_zero, Fin.cases_succ, id_eq, Pi.zero_apply,
      Pi.one_apply, Set.Icc.coe_one, mul_one] <;>
    (try push_cast) <;> (try ring)

theorem grow_one_zero (e : DiscEmbeddings o (r + 1)) :
    ((grow r 1 norm_one).config 0).precomp e = (drop (r + 1)).precomp ((pair r).precomp e) := by
  refine DiscEmbeddings.ext fun i z => congrArg e.1 ?_
  refine Prod.ext ?_ (Subtype.ext ?_) <;> revert i <;> refine Fin.cases ?_ fun i => ?_ <;>
    simp only [DiscConfiguration.toFun, DiscMotion.grow, DiscConfiguration.pair,
      DiscConfiguration.drop, ContinuousMap.coe_mk, Fin.cons_zero, Fin.cons_succ, id_eq,
      Pi.zero_apply, Pi.one_apply, Set.Icc.coe_zero] <;>
    (try push_cast) <;> (try ring)

theorem grow_neg_one_zero (e : DiscEmbeddings o (r + 1)) :
    ((grow r (-1) (by simp)).config 0).precomp e = (drop (r + 1)).precomp
      ((DiscConfiguration.relabel (swapFirst r)).precomp ((pair r).precomp e)) := by
  refine DiscEmbeddings.ext fun i z => congrArg e.1 ?_
  refine Prod.ext ?_ (Subtype.ext ?_) <;> revert i <;> refine Fin.cases ?_ fun i => ?_ <;>
    simp only [DiscConfiguration.toFun, DiscMotion.grow, DiscConfiguration.pair,
      DiscConfiguration.drop, DiscConfiguration.relabel, swapFirst, Equiv.coe_fn_mk,
      ContinuousMap.coe_mk, Fin.cons_zero, Fin.cons_succ, Fin.cases_zero, Fin.cases_succ, id_eq,
      Pi.zero_apply, Pi.one_apply, Set.Icc.coe_zero] <;>
    (try push_cast) <;> (try ring)

theorem grow_one (ε : ℂ) (hε : ‖ε‖ = 1) (e : DiscEmbeddings o (r + 1)) :
    ((grow r ε hε).config 1).precomp e = e := by
  refine DiscEmbeddings.ext fun i z => congrArg e.1 ?_
  refine Prod.ext ?_ (Subtype.ext ?_) <;> revert i <;> refine Fin.cases ?_ fun i => ?_ <;>
    simp only [DiscConfiguration.toFun, DiscMotion.grow, ContinuousMap.coe_mk, Fin.cons_zero,
      Fin.cons_succ, id_eq, Pi.zero_apply, Pi.one_apply, Set.Icc.coe_one] <;>
    (try push_cast) <;> (try ring)

theorem halfTurn_zero (e : DiscEmbeddings o (r + 1)) :
    ((halfTurn r).config 0).precomp e = (pair r).precomp e := by
  refine DiscEmbeddings.ext fun i z => congrArg e.1 ?_
  refine Prod.ext ?_ (Subtype.ext ?_) <;> revert i <;>
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) <;>
    simp only [DiscConfiguration.toFun, DiscMotion.halfTurn, DiscConfiguration.pair,
      ContinuousMap.coe_mk, Fin.cons_zero, Fin.cons_succ, id_eq, Pi.zero_apply, Pi.one_apply,
      Set.Icc.coe_zero, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

theorem halfTurn_one (e : DiscEmbeddings o (r + 1)) :
    ((halfTurn r).config 1).precomp e =
      (DiscConfiguration.relabel (swapFirst r)).precomp ((pair r).precomp e) := by
  refine DiscEmbeddings.ext fun i z => congrArg e.1 ?_
  refine Prod.ext ?_ (Subtype.ext ?_) <;> revert i <;>
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) <;>
    simp only [DiscConfiguration.toFun, DiscMotion.halfTurn, DiscConfiguration.pair,
      DiscConfiguration.relabel, swapFirst, Equiv.coe_fn_mk, ContinuousMap.coe_mk,
      Fin.cons_zero, Fin.cons_succ, Fin.cases_zero, Fin.cases_succ, id_eq, Pi.zero_apply,
      Pi.one_apply, Set.Icc.coe_one, mul_one, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.exp_pi_mul_I] <;>
    (try ring)

theorem fullTurn_zero (e : DiscEmbeddings o (r + 1)) :
    ((fullTurn r).config 0).precomp e = e := by
  refine DiscEmbeddings.ext fun i z => congrArg e.1 ?_
  refine Prod.ext ?_ (Subtype.ext ?_) <;> revert i <;> refine Fin.cases ?_ fun i => ?_ <;>
    simp only [DiscConfiguration.toFun, DiscMotion.fullTurn, ContinuousMap.coe_mk,
      Fin.cons_zero, Fin.cons_succ, id_eq, Pi.zero_apply, Pi.one_apply, Set.Icc.coe_zero,
      mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero] <;>
    (try ring)

theorem fullTurn_one (e : DiscEmbeddings o (r + 1)) :
    ((fullTurn r).config 1).precomp e = e := by
  refine DiscEmbeddings.ext fun i z => congrArg e.1 ?_
  refine Prod.ext ?_ (Subtype.ext ?_) <;> revert i <;> refine Fin.cases ?_ fun i => ?_ <;>
    simp only [DiscConfiguration.toFun, DiscMotion.fullTurn, ContinuousMap.coe_mk,
      Fin.cons_zero, Fin.cons_succ, id_eq, Pi.zero_apply, Pi.one_apply, Set.Icc.coe_one,
      mul_one, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.exp_two_pi_mul_I] <;>
    (try ring)

end DiscMotion

namespace DiscConfiguration

theorem relabel_one_precomp (e : DiscEmbeddings o r) : (relabel 1).precomp e = e := by
  refine DiscEmbeddings.ext fun i z => congrArg e.1 ?_
  refine Prod.ext ?_ (Subtype.ext ?_) <;> simp only [DiscConfiguration.toFun,
    DiscConfiguration.relabel, Equiv.Perm.coe_one, ContinuousMap.coe_mk, id_eq, Pi.zero_apply,
    Pi.one_apply] <;>
    (try ring)

theorem relabel_mul_precomp (τ τ' : Equiv.Perm (Fin r)) (e : DiscEmbeddings o r) :
    (relabel (τ * τ')).precomp e = (relabel τ').precomp ((relabel τ).precomp e) := by
  refine DiscEmbeddings.ext fun i z => congrArg e.1 ?_
  refine Prod.ext ?_ (Subtype.ext ?_) <;> simp only [DiscConfiguration.toFun,
    DiscConfiguration.relabel, Equiv.Perm.mul_apply, ContinuousMap.coe_mk, Pi.zero_apply,
    Pi.one_apply] <;>
    (try ring)

theorem pair_relabel (τ : Equiv.Perm (Fin r)) (e : DiscEmbeddings o (r + 1)) :
    (relabel (fixFirst (fixFirst τ))).precomp ((pair r).precomp e) =
      (pair r).precomp ((relabel (fixFirst τ)).precomp e) := by
  refine DiscEmbeddings.ext fun i z => congrArg e.1 ?_
  refine Prod.ext ?_ (Subtype.ext ?_) <;> revert i <;>
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) <;> simp only [DiscConfiguration.toFun,
      DiscConfiguration.pair, DiscConfiguration.relabel, fixFirst_zero, fixFirst_succ,
      ContinuousMap.coe_mk, Fin.cons_zero, Fin.cons_succ, id_eq, Pi.zero_apply, Pi.one_apply]
      <;>
    (try ring)

theorem drop_relabel (τ : Equiv.Perm (Fin r)) (e : DiscEmbeddings o (r + 1)) :
    (relabel τ).precomp ((drop r).precomp e) =
      (drop r).precomp ((relabel (fixFirst τ)).precomp e) := by
  refine DiscEmbeddings.ext fun i z => congrArg e.1 ?_
  refine Prod.ext ?_ (Subtype.ext ?_) <;> simp only [DiscConfiguration.toFun,
    DiscConfiguration.drop, DiscConfiguration.relabel, fixFirst_succ, ContinuousMap.coe_mk,
    Pi.zero_apply, Pi.one_apply]

theorem pair_pair (e : DiscEmbeddings o (r + 2)) :
    (pair (r + 2)).precomp ((relabel (swapOuter r)).precomp ((pair (r + 1)).precomp e)) =
      (relabel (reverseFour r)).precomp ((pair (r + 2)).precomp
        ((relabel (swapOuter r)).precomp ((pair (r + 1)).precomp
          ((relabel (swapFirst r)).precomp e)))) := by
  refine DiscEmbeddings.ext fun i z => congrArg e.1 ?_
  refine Prod.ext ?_ (Subtype.ext ?_) <;> revert i <;>
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => ?_))) <;>
    simp only [DiscConfiguration.toFun, DiscConfiguration.pair, DiscConfiguration.relabel,
      swapFirst, swapOuter, reverseFour, Equiv.coe_fn_mk, ContinuousMap.coe_mk, Fin.cons_zero,
      Fin.cons_succ, Fin.cases_zero, Fin.cases_succ, id_eq, Pi.zero_apply, Pi.one_apply] <;>
    (try ring)

theorem drop_drop (e : DiscEmbeddings o (r + 2)) :
    (drop r).precomp ((drop (r + 1)).precomp e) =
      (drop r).precomp ((drop (r + 1)).precomp ((relabel (swapFirst r)).precomp e)) := by
  refine DiscEmbeddings.ext fun i z => congrArg e.1 ?_
  refine Prod.ext ?_ (Subtype.ext ?_) <;>
    simp only [DiscConfiguration.toFun, DiscConfiguration.drop, DiscConfiguration.relabel,
      swapFirst, Equiv.coe_fn_mk, ContinuousMap.coe_mk, Fin.cases_succ, Pi.zero_apply,
      Pi.one_apply] <;>
    (try ring)

theorem pair_drop (e : DiscEmbeddings o (r + 2)) :
    (pair r).precomp ((drop (r + 1)).precomp ((relabel (swapFirst r)).precomp e)) =
      (relabel (swapFirst r)).precomp ((drop (r + 2)).precomp
        ((relabel (swapOuter r)).precomp ((pair (r + 1)).precomp e))) := by
  refine DiscEmbeddings.ext fun i z => congrArg e.1 ?_
  refine Prod.ext ?_ (Subtype.ext ?_) <;> revert i <;>
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) <;>
    simp only [DiscConfiguration.toFun, DiscConfiguration.pair, DiscConfiguration.drop,
      DiscConfiguration.relabel, swapFirst, swapOuter, Equiv.coe_fn_mk, ContinuousMap.coe_mk,
      Fin.cons_zero, Fin.cons_succ, Fin.cases_zero, Fin.cases_succ, id_eq, Pi.zero_apply,
      Pi.one_apply] <;>
    (try ring)

end DiscConfiguration

end Ends

end Canon

end
