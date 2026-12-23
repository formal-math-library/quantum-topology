/-
Chain homotopies of cochains built from cones.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# Homotopies of cochains from cones

Let `R` be a map of complexes of real cochains that kills the constants in degree zero. If the
source has cones, so that pulling back along them contracts it, then `R` is null-homotopic by the
recursion that cones, at a base point read off from the argument, what the lower degrees leave.
The homotopy is given by finitely many values of the cochain, so it is bounded on bounded
cochains, and it commutes with whatever commutes with the cones, the base points and `R`.

## Main results

* `ConeHomotopy.map_eq_of_cone`: the homotopy identity.
* `ConeHomotopy.map_coboundary_eq`: `R` of a coboundary is the coboundary of the homotopy.
* `ConeHomotopy.homotopy_bound`: the homotopy keeps bounded cochains bounded.
* `ConeHomotopy.homotopy_comp`: naturality.
-/

noncomputable section

namespace ConeHomotopy

variable {U : Type*} {S T : ℕ → Type*}
  (dS : ∀ k, (S k → ℝ) →ₗ[ℝ] (S (k + 1) → ℝ)) (dT : ∀ k, (T k → ℝ) →ₗ[ℝ] (T (k + 1) → ℝ))
  (cone : ∀ k, U → S k → S (k + 1)) (base : ∀ k, T k → U)
  (R : ∀ k, (S k → ℝ) →ₗ[ℝ] (T k → ℝ))

/-- The homotopy: in degree zero the value of `R` on the pull-back along the cone at the base
point, and above that what the homotopy of one degree less leaves of it. -/
def homotopy : ∀ k, (S (k + 1) → ℝ) →ₗ[ℝ] (T k → ℝ)
  | 0 => LinearMap.pi fun t =>
      LinearMap.proj t ∘ₗ R 0 ∘ₗ LinearMap.funLeft ℝ ℝ (cone 0 (base 0 t))
  | k + 1 => LinearMap.pi fun t =>
      (LinearMap.proj t ∘ₗ R (k + 1) - LinearMap.proj t ∘ₗ dT k ∘ₗ homotopy k) ∘ₗ
        LinearMap.funLeft ℝ ℝ (cone (k + 1) (base (k + 1) t))

/-- The homotopy in degree zero. -/
theorem homotopy_zero_apply (f : S 1 → ℝ) (t : T 0) :
    homotopy dT cone base R 0 f t = R 0 (f ∘ cone 0 (base 0 t)) t :=
  rfl

/-- The homotopy in positive degree. -/
theorem homotopy_succ_apply {k : ℕ} (f : S (k + 2) → ℝ) (t : T (k + 1)) :
    homotopy dT cone base R (k + 1) f t =
      R (k + 1) (f ∘ cone (k + 1) (base (k + 1) t)) t -
        dT k (homotopy dT cone base R k (f ∘ cone (k + 1) (base (k + 1) t))) t :=
  rfl

variable {dS dT cone base R} {N : ℕ}

/-- **The homotopy identity** in every degree up to `N` in which the cones contract. -/
theorem map_eq_of_cone (hd : ∀ k (x : T k → ℝ), dT (k + 1) (dT k x) = 0)
    (hR : ∀ k < N, ∀ x, R (k + 1) (dS k x) = dT k (R k x))
    (hR0 : ∀ c : ℝ, R 0 (fun _ => c) = 0)
    (hcone0 : ∀ u, ∀ x : S 0 → ℝ, ∃ c : ℝ, dS 0 x ∘ cone 0 u = x - fun _ => c)
    (hcone : ∀ k < N, ∀ u, ∀ f : S (k + 1) → ℝ,
      dS (k + 1) f ∘ cone (k + 1) u = f - dS k (f ∘ cone k u)) :
    ∀ k < N, ∀ f : S (k + 1) → ℝ, R (k + 1) f = dT k (homotopy dT cone base R k f) +
      homotopy dT cone base R (k + 1) (dS (k + 1) f) := by
  intro k
  induction k with
  | zero =>
    intro hk f
    funext t
    have h0 : ∀ x, homotopy dT cone base R 0 (dS 0 x) = R 0 x := fun x => by
      funext s
      obtain ⟨c, hc⟩ := hcone0 (base 0 s) x
      rw [homotopy_zero_apply, hc, map_sub, hR0, sub_zero]
    rw [Pi.add_apply, homotopy_succ_apply, hcone 0 hk]
    simp only [map_sub, hR 0 hk, h0, Pi.sub_apply]
    ring
  | succ k ih =>
    intro hk f
    have ih' := ih (Nat.lt_of_succ_lt hk)
    funext t
    rw [Pi.add_apply, homotopy_succ_apply, hcone (k + 1) hk]
    set u := base (k + 2) t
    have hx : dT (k + 1) (R (k + 1) (f ∘ cone (k + 1) u)) =
        dT (k + 1) (homotopy dT cone base R (k + 1) (dS (k + 1) (f ∘ cone (k + 1) u))) := by
      rw [ih', map_add, hd, zero_add]
    simp only [map_sub, hR (k + 1) hk, hx, Pi.sub_apply]
    ring

/-- On coboundaries `R` is the coboundary of the homotopy, one degree above the identity. -/
theorem map_coboundary_eq (hd : ∀ k (x : T k → ℝ), dT (k + 1) (dT k x) = 0)
    (hR : ∀ k ≤ N + 1, ∀ x, R (k + 1) (dS k x) = dT k (R k x))
    (hR0 : ∀ c : ℝ, R 0 (fun _ => c) = 0)
    (hcone0 : ∀ u, ∀ x : S 0 → ℝ, ∃ c : ℝ, dS 0 x ∘ cone 0 u = x - fun _ => c)
    (hcone : ∀ k ≤ N, ∀ u, ∀ f : S (k + 1) → ℝ,
      dS (k + 1) f ∘ cone (k + 1) u = f - dS k (f ∘ cone k u))
    (η : S (N + 1) → ℝ) :
    R (N + 2) (dS (N + 1) η) = dT (N + 1) (homotopy dT cone base R (N + 1) (dS (N + 1) η)) := by
  rw [hR (N + 1) le_rfl, map_eq_of_cone hd
    (fun k hk x => hR k (Nat.le_succ_of_le (Nat.lt_succ_iff.1 hk)) x) hR0 hcone0
    (fun k hk => hcone k (Nat.lt_succ_iff.1 hk)) N (Nat.lt_succ_self N) η, map_add, hd, zero_add]

/-- The homotopy of a bounded cochain is bounded. -/
theorem homotopy_bound (hdT : ∀ k (x : T k → ℝ) (C : ℝ), (∀ s, |x s| ≤ C) →
      ∀ t, |dT k x t| ≤ (k + 2 : ℝ) * C)
    {D : ℝ} (hRb : ∀ k (x : S k → ℝ) (C : ℝ), (∀ s, |x s| ≤ C) → ∀ t, |R k x t| ≤ D * C) :
    ∀ k, ∃ B : ℝ, ∀ (f : S (k + 1) → ℝ) (C : ℝ), (∀ s, |f s| ≤ C) →
      ∀ t, |homotopy dT cone base R k f t| ≤ B * C := by
  intro k
  induction k with
  | zero => exact ⟨D, fun f C hC t => hRb 0 _ C (fun s => hC _) t⟩
  | succ k ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨D + (k + 2) * B, fun f C hC t => ?_⟩
    rw [homotopy_succ_apply, add_mul, mul_assoc]
    exact (abs_sub _ _).trans (add_le_add (hRb _ _ C (fun s => hC _) t)
      (hdT k _ _ (fun s => hB _ C (fun s => hC _) s) t))

/-- The homotopy commutes with maps that commute with cones, base points, coboundary and `R`. -/
theorem homotopy_comp {γS : ∀ k, S k → S k} {γT : ∀ k, T k → T k} {γU : U → U}
    (hcone : ∀ k u s, γS (k + 1) (cone k u s) = cone k (γU u) (γS k s))
    (hbase : ∀ k t, base k (γT k t) = γU (base k t))
    (hdT : ∀ k (x : T k → ℝ), dT k x ∘ γT (k + 1) = dT k (x ∘ γT k))
    (hR : ∀ k (x : S k → ℝ), R k x ∘ γT k = R k (x ∘ γS k)) :
    ∀ k (f : S (k + 1) → ℝ), homotopy dT cone base R k f ∘ γT k =
      homotopy dT cone base R k (f ∘ γS (k + 1)) := by
  intro k
  have key : ∀ k t (f : S (k + 1) → ℝ), (f ∘ cone k (base k (γT k t))) ∘ γS k =
      (f ∘ γS (k + 1)) ∘ cone k (base k t) := fun k t f => funext fun s => by
    simp only [Function.comp_apply, hbase, hcone]
  induction k with
  | zero =>
    intro f
    funext t
    rw [Function.comp_apply, homotopy_zero_apply, homotopy_zero_apply]
    refine (congrFun (hR 0 _) t).trans ?_
    rw [key 0]
  | succ k ih =>
    intro f
    funext t
    rw [Function.comp_apply, homotopy_succ_apply, homotopy_succ_apply]
    refine congrArg₂ (· - ·) ((congrFun (hR (k + 1) _) t).trans ?_)
      ((congrFun (hdT k _) t).trans ?_)
    · rw [key (k + 1)]
    · rw [ih, key (k + 1)]

end ConeHomotopy
