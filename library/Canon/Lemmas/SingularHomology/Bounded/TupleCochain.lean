/-
Bounded cochains on tuples and their alternation.
-/
import Canon.Lemmas.SingularHomology.Bounded.ConeHomotopy
import Canon.Lemmas.GroupCohomology.TuplePrism
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Bounded cochains on tuples

Real functions on the tuples of a type form a complex under `groupCohomology.tupleCoboundary`,
contracted by prepending a point. Its alternation is a map of complexes, it does not increase
the supremum, and it vanishes on tuples
with a repeated entry. A bounded cocycle pulled back along one map differs from its alternation
pulled back along another by the coboundary of a bounded cochain, which is invariant if the
cocycle is and the maps are equivariant.

## Main definitions

* `TupleCochain.coboundary`: the coboundary, as a linear map.
* `TupleCochain.alternation`: the alternation.

## Main results

* `TupleCochain.coboundary_alternation`: the alternation is a map of complexes.
* `TupleCochain.exists_bounded_primitive`: the comparison of two maps up to alternation.
-/

noncomputable section

open Equiv

namespace TupleCochain

variable {V W : Type*}

/-- The coboundary of real functions on tuples, as a linear map. -/
def coboundary (V : Type*) (k : ℕ) :
    ((Fin (k + 1) → V) → ℝ) →ₗ[ℝ] ((Fin (k + 2) → V) → ℝ) where
  toFun f := groupCohomology.tupleCoboundary f
  map_add' f g := funext fun v => by
    simp [groupCohomology.tupleCoboundary, smul_add, Finset.sum_add_distrib]
  map_smul' r f := funext fun v => by
    simp [groupCohomology.tupleCoboundary, Finset.mul_sum, mul_left_comm]

/-- The coboundary at a tuple. -/
theorem coboundary_apply {k : ℕ} (f : (Fin (k + 1) → V) → ℝ) (v : Fin (k + 2) → V) :
    coboundary V k f v = ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) * f (v ∘ i.succAbove) := by
  simp [coboundary, groupCohomology.tupleCoboundary]

/-- The coboundary squares to zero. -/
theorem coboundary_coboundary {k : ℕ} (f : (Fin (k + 1) → V) → ℝ) :
    coboundary V (k + 1) (coboundary V k f) = 0 :=
  funext fun v => groupCohomology.tupleCoboundary_tupleCoboundary k f v

/-- The coboundary commutes with maps of the entries. -/
theorem coboundary_comp {k : ℕ} (g : V → W) (f : (Fin (k + 1) → W) → ℝ) (v : Fin (k + 2) → V) :
    coboundary W k f (g ∘ v) = coboundary V k (fun u => f (g ∘ u)) v := by
  simp only [coboundary_apply, Function.comp_assoc]

/-- A bound on a function bounds its coboundary. -/
theorem abs_coboundary_le {k : ℕ} {f : (Fin (k + 1) → V) → ℝ} {C : ℝ} (hC : ∀ u, |f u| ≤ C)
    (v : Fin (k + 2) → V) : |coboundary V k f v| ≤ (k + 2 : ℝ) * C := by
  rw [coboundary_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans_eq
    (show ∑ _i : Fin (k + 2), C = (k + 2 : ℝ) * C by simp))
  rw [abs_mul, abs_neg_one_pow, one_mul]
  exact hC _

/-- The coboundary of a function along the cone from `u`. -/
theorem coboundary_cons {k : ℕ} (f : (Fin (k + 2) → V) → ℝ) (u : V) (v : Fin (k + 2) → V) :
    coboundary V (k + 1) f (Fin.cons u v) =
      f v - coboundary V k (fun w => f (Fin.cons u w)) v :=
  eq_sub_of_add_eq' (groupCohomology.tupleCoboundary_cons_add f u v)

/-- The coboundary of a function of one point along the cone from `u`. -/
theorem coboundary_zero_cons (f : (Fin 1 → V) → ℝ) (u : V) (v : Fin 1 → V) :
    coboundary V 0 f (Fin.cons u v) = f v - f fun _ => u := by
  rw [coboundary_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul, sub_eq_add_neg]
  refine congrArg₂ (fun a b => f a + -f b) (funext fun j => ?_) (funext fun j => ?_) <;>
    simp [Fin.fin_one_eq_zero j]

/-- The alternation: the mean over the permutations, with their signs. -/
def alternation (V : Type*) (k : ℕ) :
    ((Fin (k + 1) → V) → ℝ) →ₗ[ℝ] ((Fin (k + 1) → V) → ℝ) :=
  LinearMap.pi fun v => ((k + 1).factorial : ℝ)⁻¹ •
    ∑ σ : Perm (Fin (k + 1)), ((Perm.sign σ : ℤ) : ℝ) • LinearMap.proj (v ∘ σ)

/-- The alternation at a tuple. -/
theorem alternation_apply {k : ℕ} (f : (Fin (k + 1) → V) → ℝ) (v : Fin (k + 1) → V) :
    alternation V k f v = ((k + 1).factorial : ℝ)⁻¹ *
      ∑ σ : Perm (Fin (k + 1)), ((Perm.sign σ : ℤ) : ℝ) * f (v ∘ σ) := by
  simp [alternation, LinearMap.sum_apply]

/-- The sign of a permutation has absolute value one. -/
theorem abs_sign {n : ℕ} (σ : Perm (Fin n)) : |((Perm.sign σ : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]

/-- The alternation does not increase a bound. -/
theorem abs_alternation_le {k : ℕ} {f : (Fin (k + 1) → V) → ℝ} {C : ℝ} (hC : ∀ u, |f u| ≤ C)
    (v : Fin (k + 1) → V) : |alternation V k f v| ≤ C := by
  rw [alternation_apply, abs_mul, abs_inv, Nat.abs_cast,
    inv_mul_le_iff₀ (by exact_mod_cast Nat.factorial_pos _)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun σ _ => ?_).trans_eq
    (show ∑ _σ : Perm (Fin (k + 1)), C = ((k + 1).factorial : ℝ) * C by
      simp [Fintype.card_perm]))
  rw [abs_mul, abs_sign, one_mul]
  exact hC _

/-- Permuting the entries multiplies the alternation by the sign. -/
theorem alternation_comp_perm {k : ℕ} (f : (Fin (k + 1) → V) → ℝ) (v : Fin (k + 1) → V)
    (τ : Perm (Fin (k + 1))) :
    alternation V k f (v ∘ τ) = ((Perm.sign τ : ℤ) : ℝ) * alternation V k f v := by
  rw [alternation_apply, alternation_apply, mul_left_comm]
  refine congrArg _ ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft τ⁻¹), Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h : (v ∘ τ) ∘ (τ⁻¹ * σ : Perm (Fin (k + 1))) = v ∘ σ := funext fun j => by simp
  rw [Equiv.coe_mulLeft, h, Perm.sign_mul, Perm.sign_inv, ← mul_assoc]
  norm_cast

/-- The alternation vanishes on a tuple with a repeated entry. -/
theorem alternation_eq_zero {k : ℕ} (f : (Fin (k + 1) → V) → ℝ) {v : Fin (k + 1) → V}
    {i j : Fin (k + 1)} (hij : i ≠ j) (hv : v i = v j) : alternation V k f v = 0 := by
  have h : v ∘ Equiv.swap i j = v := by
    funext l
    simp only [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs with h1 h2
    exacts [h1 ▸ hv.symm, h2 ▸ hv, rfl]
  have h2 := alternation_comp_perm f v (Equiv.swap i j)
  rw [h, Perm.sign_swap hij] at h2
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h2
  linarith

/-- The alternation of a function of one point is the function. -/
theorem alternation_zero (f : (Fin 1 → V) → ℝ) : alternation V 0 f = f := by
  funext v
  simp [alternation_apply]

/-- The alternation commutes with maps of the entries. -/
theorem alternation_comp {k : ℕ} (g : V → W) (f : (Fin (k + 1) → W) → ℝ) (v : Fin (k + 1) → V) :
    alternation W k f (g ∘ v) = alternation V k (fun u => f (g ∘ u)) v := by
  simp only [alternation_apply, Function.comp_assoc]

/-- **The alternation is a map of complexes.** -/
theorem coboundary_alternation {k : ℕ} (f : (Fin (k + 1) → V) → ℝ) :
    coboundary V k (alternation V k f) = alternation V (k + 1) (coboundary V k f) := by
  funext v
  simp only [coboundary_apply, alternation_apply, Finset.mul_sum]
  -- the permutation with given value at `j` and given action on the other entries
  let P : Fin (k + 2) → Fin (k + 2) × Perm (Fin (k + 1)) → Perm (Fin (k + 2)) := fun j p =>
    (Fin.cycleRange p.1).symm * Perm.decomposeFin.symm (0, p.2) * Fin.cycleRange j
  have hval : ∀ j p, P j p j = p.1 := fun j p => by
    simp [P, Fin.cycleRange_self, Perm.decomposeFin_symm_apply_zero]
  have hsucc : ∀ j p l, P j p (j.succAbove l) = p.1.succAbove (p.2 l) := fun j p l => by
    simp [P, Fin.cycleRange_succAbove, Perm.decomposeFin_symm_apply_succ,
      Fin.cycleRange_symm_succ]
  have hsign : ∀ j p, ((Perm.sign (P j p) : ℤ) : ℝ) * (-1) ^ (j : ℕ) =
      (-1) ^ (p.1 : ℕ) * ((Perm.sign p.2 : ℤ) : ℝ) := fun j p => by
    simp only [P, Perm.sign_mul, Perm.sign_symm, Fin.sign_cycleRange,
      Perm.decomposeFin.symm_sign, if_true, one_mul]
    push_cast
    rcases neg_one_pow_eq_or ℝ (j : ℕ) with h | h <;> rw [h] <;> ring
  have hbij : ∀ j, Function.Bijective (P j) := fun j => by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun p q h => ?_, ?_⟩
    · have h1 : p.1 = q.1 := by rw [← hval j p, h, hval]
      refine Prod.ext h1 (Equiv.ext fun l => Fin.succAbove_right_injective (p := q.1) ?_)
      rw [← hsucc j q, ← h, hsucc, h1]
    · simp [Fintype.card_perm, Nat.factorial_succ]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Perm (Fin (k + 2)))))]
  calc ∑ i : Fin (k + 2), ∑ τ : Perm (Fin (k + 1)), (-1 : ℝ) ^ (i : ℕ) *
        (((k + 1).factorial : ℝ)⁻¹ * (((Perm.sign τ : ℤ) : ℝ) * f ((v ∘ i.succAbove) ∘ τ)))
      = ∑ _j : Fin (k + 2), ((k + 2).factorial : ℝ)⁻¹ * ∑ p : Fin (k + 2) × Perm (Fin (k + 1)),
          (-1 : ℝ) ^ (p.1 : ℕ) * ((Perm.sign p.2 : ℤ) : ℝ) *
            f ((v ∘ p.1.succAbove) ∘ p.2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Nat.factorial_succ (k + 1)]
        push_cast
        field_simp
        ring
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Fintype.sum_bijective (P j) (hbij j) _ _ fun p => ?_
        have h : (v ∘ P j p) ∘ j.succAbove = (v ∘ p.1.succAbove) ∘ p.2 :=
          funext fun l => congrArg v (hsucc j p l)
        rw [h, ← hsign]
        ring

/-- **Two maps, one followed by alternation, agree up to the coboundary of a bounded cochain.**
The primitive of a bounded cocycle is invariant if the cocycle is and the maps are
equivariant. -/
theorem exists_bounded_primitive (g₀ g₁ : V → W) (f : (Fin 4 → W) → ℝ)
    (hf : coboundary W 3 f = 0) {C : ℝ} (hC : ∀ v, |f v| ≤ C) :
    ∃ b : (Fin 3 → V) → ℝ, (∃ B, ∀ t, |b t| ≤ B) ∧
      (∀ v, f (g₀ ∘ v) - alternation W 3 f (g₁ ∘ v) = coboundary V 2 b v) ∧
      ∀ (γV : V → V) (γW : W → W), (∀ x, g₀ (γV x) = γW (g₀ x)) →
        (∀ x, g₁ (γV x) = γW (g₁ x)) → (∀ v, f (γW ∘ v) = f v) → ∀ t, b (γV ∘ t) = b t := by
  let R : ∀ k, ((Fin (k + 1) → W) → ℝ) →ₗ[ℝ] ((Fin (k + 1) → V) → ℝ) := fun k =>
    LinearMap.funLeft ℝ ℝ (g₀ ∘ ·) - LinearMap.funLeft ℝ ℝ (g₁ ∘ ·) ∘ₗ alternation W k
  have hRapp : ∀ k x v, R k x v = x (g₀ ∘ v) - alternation W k x (g₁ ∘ v) := fun k x v => rfl
  let cone : ∀ k, W → (Fin (k + 1) → W) → (Fin (k + 2) → W) := fun _ u s => Fin.cons u s
  let base : ∀ k, (Fin (k + 1) → V) → W := fun _ t => g₀ (t 0)
  let K := ConeHomotopy.homotopy (coboundary V) cone base R
  have hR : ∀ k, ∀ x, R (k + 1) (coboundary W k x) = coboundary V k (R k x) := fun k x => by
    funext v
    rw [hRapp, ← coboundary_alternation, coboundary_comp, coboundary_comp, ← Pi.sub_apply,
      ← map_sub]
    rfl
  have hbound : ∃ B, ∀ t, |K 2 f t| ≤ B := by
    obtain ⟨B, hB⟩ := ConeHomotopy.homotopy_bound (dT := coboundary V) (cone := cone)
      (base := base) (R := R) (fun k x C' h => abs_coboundary_le h) (D := 2)
      (fun k x C' h t => by
        rw [hRapp, two_mul]
        exact (abs_sub _ _).trans (add_le_add (h _) (abs_alternation_le h _))) 2
    exact ⟨B * C, hB f C hC⟩
  refine ⟨K 2 f, hbound, fun v => ?_, fun γV γW h₀ h₁ hinv t => ?_⟩
  · have hη : f = coboundary W 2 fun w => f (Fin.cons (g₀ (v 0)) w) := funext fun w => by
      have h := coboundary_cons f (g₀ (v 0)) w
      rw [hf, Pi.zero_apply] at h
      linarith
    have key := fun η =>
      ConeHomotopy.map_coboundary_eq (S := fun k => Fin (k + 1) → W)
        (T := fun k => Fin (k + 1) → V) (dS := coboundary W) (dT := coboundary V)
        (cone := cone) (base := base) (R := R) (N := 1) (fun k x => coboundary_coboundary x)
        (fun k _ x => hR k x) (fun c => funext fun w => by simp [hRapp, alternation_zero])
        (fun u x => ⟨x fun _ => u, funext fun w => coboundary_zero_cons x u w⟩)
        (fun k _ u x => funext fun w => coboundary_cons x u w) η
    simp only [Nat.reduceAdd] at key
    set η : (Fin 3 → W) → ℝ := fun w => f (Fin.cons (g₀ (v 0)) w)
    calc f (g₀ ∘ v) - alternation W 3 f (g₁ ∘ v) = R 3 f v := (hRapp 3 f v).symm
      _ = R 3 (coboundary W 2 η) v := congrFun (congrArg (R 3) hη) v
      _ = coboundary V 2 (K 2 (coboundary W 2 η)) v := congrFun (key η) v
      _ = coboundary V 2 (K 2 f) v :=
        congrFun (congrArg (fun x => coboundary V 2 (K 2 x)) hη.symm) v
  · have h := ConeHomotopy.homotopy_comp (dT := coboundary V) (cone := cone) (base := base)
      (R := R) (γS := fun k (s : Fin (k + 1) → W) => γW ∘ s)
      (γT := fun k (s : Fin (k + 1) → V) => γV ∘ s) (γU := γW)
      (fun k u s => funext fun j => by refine Fin.cases ?_ (fun j => ?_) j <;> simp [cone])
      (fun k s => h₀ _) (fun k x => funext fun s => coboundary_comp γV x s)
      (fun k x => funext fun s => by
        have e₀ : g₀ ∘ γV ∘ s = γW ∘ g₀ ∘ s := funext fun j => h₀ _
        have e₁ : g₁ ∘ γV ∘ s = γW ∘ g₁ ∘ s := funext fun j => h₁ _
        simp only [Function.comp_apply, hRapp, e₀, e₁, alternation_comp γW]
        rfl) 2 f
    rw [show f ∘ (fun s : Fin 4 → W => γW ∘ s) = f from funext hinv] at h
    exact congrFun h t

end TupleCochain
