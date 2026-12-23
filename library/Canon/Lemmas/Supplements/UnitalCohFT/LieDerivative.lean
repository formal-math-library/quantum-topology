/-
Homogeneity of a cohomological field theory as a Lie derivative.
-/
import Canon.Lemmas.Supplements.UnitalCohFT.Family

/-!
# Homogeneity as a Lie derivative

The terms `(-1)^m / m! π_*Ω(v, u, …, u)` of the family `_uΩ(v)` of a cohomological field theory are
homogeneous polynomials in the point `u`. The theory is homogeneous exactly if the formal series of
these terms is homogeneous under the Lie derivative along the Euler field.

## Main results

* `UnitalCohFT.isHomogeneous_iff_lieDerivative`: homogeneity in the terms of the source.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli
open StableMappingClass StableMappingClass.Recon FurtherTheory.Translation

noncomputable section

namespace UnitalCohFT

variable {M : ModuliIntersectionData.{1}} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **The derivative of a repeated insertion** in the vector `u`, in the direction `w`. -/
theorem hasDerivAt_insertion_pow (hM : M.IsDeligneMumford) {Θ : M.ClassFamily V}
    (hΘ : Θ ∈ M.naturalFamilies V) (u w : V) (m : ℕ) {g n : ℕ} (h : 2 < 2 * g + n) (v : Fin n → V)
    (γ : ComplexCohomology (M.space g n)) :
    HasDerivAt (fun t : ℂ => M.integral g n ((insertion M (u + t • w) ^ m) Θ g n v * γ))
      (m * M.integral g n (insertion M w ((insertion M u ^ (m - 1)) Θ) g n v * γ)) 0 := by
  induction m generalizing n with
  | zero =>
    simp only [pow_zero, Module.End.one_apply, Nat.cast_zero, zero_mul]
    exact hasDerivAt_const _ _
  | succ m ih =>
    have hS (a : V) := insertion_pow_mem hM hΘ a m
    have h' : 2 < 2 * g + (n + 1) := by omega
    have e (t : ℂ) : M.integral g n ((insertion M (u + t • w) ^ (m + 1)) Θ g n v * γ) =
        M.integral g (n + 1) ((insertion M (u + t • w) ^ m) Θ g (n + 1) (Fin.snoc v u) *
          ComplexCohomology.pullback (M.forget h) γ) +
        t * M.integral g (n + 1) ((insertion M (u + t • w) ^ m) Θ g (n + 1) (Fin.snoc v w) *
          ComplexCohomology.pullback (M.forget h) γ) := by
      obtain ⟨W, hW⟩ := (hS (u + t • w) g (n + 1) h').1
      have h1 : W (Fin.snoc v (u + t • w)) = W (Fin.snoc v u) + t • W (Fin.snoc v w) :=
        (map_add (W.curryRight v) u (t • w)).trans (congrArg _ (map_smul (W.curryRight v) t w))
      rw [pow_succ', Module.End.mul_apply, isPushforward_insertion hM (hS _) _ h v γ, hW, hW, hW,
        h1, add_mul, map_add, smul_mul_assoc, map_smul, smul_eq_mul]
    simp only [e]
    refine ((ih h' (Fin.snoc v u) _).add
      ((hasDerivAt_id _).mul (ih h' (Fin.snoc v w) _))).congr_deriv ?_
    rw [zero_smul, add_zero, one_mul, zero_mul, add_zero, Nat.add_sub_cancel,
      ← isPushforward_insertion hM (hS u) w h v γ]
    rcases m with _ | m
    · simp
    · have hm := insertion_pow_mem hM hΘ u m
      rw [Nat.add_sub_cancel, ← isPushforward_insertion hM (insertion_mem hM hm w) u h v γ,
        insertion_comm hM hm u w h, pow_succ' _ m, Module.End.mul_apply]
      push_cast
      ring

variable [FiniteDimensional ℂ V] (F : UnitalCohFT M V)

/-- **Homogeneity in the terms of the source.** Let `Z m u v = (-1)^m / m! π_*Ω(v, u, …, u)` be the
terms of the family `_uΩ(v)`, homogeneous polynomials in `u` with values in the cohomology of the
moduli space. The theory is homogeneous exactly if the formal series of these terms is homogeneous
of weight `(g - 1) δ` for the operator `ℒ⁺` of the Euler field `ξ(u) = -r + u - μ u`: in every
degree `m` in `u`, the derivative along `ξ` and half the degree are `(g - 1) δ` times the term and
the terms with `μ`, the operator `ℒ⁺` on constant fields, applied to one of the vectors. -/
theorem isHomogeneous_iff_lieDerivative (μ : Module.End ℂ V) (δ : ℂ) (r : V) :
    F.IsHomogeneous μ δ r ↔ ∀ (g n : ℕ) (h : 2 < 2 * g + n)
      (Z : ℕ → V → (Fin n → V) → ComplexCohomology (M.space g n)),
      (∀ m u v, IsPushforward (M.forgetMany h m) (M.integral g (n + m)) (M.integral g n)
        (((-1) ^ m / m.factorial : ℂ) • F.omega g (n + m) (Fin.append v fun _ => u)) (Z m u v)) →
      ∀ m u v γ,
        deriv (fun t : ℂ => M.integral g n (Z (m + 1) (u + t • -r) v * γ)) 0 +
          deriv (fun t : ℂ => M.integral g n (Z m (u + t • (u - μ u)) v * γ)) 0 +
            M.integral g n (ComplexCohomology.halfDegree (M.space g n) (Z m u v) * γ) =
          M.integral g n (((((g : ℂ) - 1) * δ) • Z m u v +
            ∑ i, Z m u (Function.update v i (μ (v i)))) * γ) := by
  have hM := F.isDeligneMumford
  have hΘ := F.omega_mem
  have hS := insertion_pow_mem hM hΘ
  have key (g n : ℕ) (h : 2 < 2 * g + n) (m : ℕ) (u : V) (v : Fin n → V) :=
    IsPushforward.smul ((-1) ^ m / m.factorial : ℂ) (isPushforward_insertion_pow hM hΘ u h v m)
  have hneg {g n : ℕ} (h : 2 < 2 * g + n) (v : Fin n → V) (u : V) (m : ℕ) :
      insertion M (-r) ((insertion M u ^ m) fun g n v => F.omega g n v) g n v =
        -insertion M r ((insertion M u ^ m) fun g n v => F.omega g n v) g n v := by
    have h0 := insertion_sub hM (hS u m) r r h v
    have h1 := insertion_sub hM (hS u m) 0 r h v
    rw [sub_self, sub_self] at h0
    rwa [h0, zero_sub, zero_sub] at h1
  have hlie {g n : ℕ} (h : 2 < 2 * g + n) (m : ℕ) (u : V) (v : Fin n → V)
      (γ : ComplexCohomology (M.space g n)) :
      deriv (fun t : ℂ => M.integral g n ((((-1) ^ (m + 1) / (m + 1).factorial : ℂ) •
          (insertion M (u + t • -r) ^ (m + 1)) (fun g n v => F.omega g n v) g n v) * γ)) 0 +
        deriv (fun t : ℂ => M.integral g n ((((-1) ^ m / m.factorial : ℂ) •
          (insertion M (u + t • (u - μ u)) ^ m) (fun g n v => F.omega g n v) g n v) * γ)) 0 +
        M.integral g n (ComplexCohomology.halfDegree (M.space g n) (((-1) ^ m / m.factorial : ℂ) •
          (insertion M u ^ m) (fun g n v => F.omega g n v) g n v) * γ) =
      ((-1) ^ m / m.factorial : ℂ) * M.integral g n
        ((ComplexCohomology.halfDegree (M.space g n)
            ((insertion M u ^ m) (fun g n v => F.omega g n v) g n v) +
          insertion M r ((insertion M u ^ m) fun g n v => F.omega g n v) g n v +
          (m : ℂ) • insertion M (u - μ u)
            ((insertion M u ^ (m - 1)) fun g n v => F.omega g n v) g n v) * γ) := by
    have h1 := (hasDerivAt_insertion_pow hM hΘ u (-r) (m + 1) h v γ).const_mul
      ((-1) ^ (m + 1) / (m + 1).factorial : ℂ)
    have h2 := (hasDerivAt_insertion_pow hM hΘ u (u - μ u) m h v γ).const_mul
      ((-1) ^ m / m.factorial : ℂ)
    simp only [smul_mul_assoc, map_smul, smul_eq_mul]
    rw [h1.deriv, h2.deriv, Nat.add_sub_cancel, hneg h, add_mul, add_mul, map_add, map_add, neg_mul,
      map_neg, smul_mul_assoc, map_smul, smul_eq_mul, Nat.factorial_succ, pow_succ]
    have := Nat.cast_ne_zero (R := ℂ).2 m.factorial_ne_zero
    have := Nat.cast_ne_zero (R := ℂ).2 m.succ_ne_zero
    push_cast at *
    field_simp
    ring
  constructor
  · intro hF g n h Z hZ m u v γ
    have e (m u v) : Z m u v = ((-1) ^ m / m.factorial : ℂ) •
        (insertion M u ^ m) (fun g n v => F.omega g n v) g n v :=
      IsPushforward.unique (fun _ => eq_zero_of_integral_mul hM h) (hZ m u v) (key g n h m u v)
    simp only [e]
    rw [hlie h, F.halfDegree_insertion_pow hF u m h v, smul_comm, ← Finset.smul_sum, ← smul_add,
      smul_mul_assoc, map_smul, smul_eq_mul]
  · intro hF g n h v
    have h1 := hF g n h (fun m u v => ((-1) ^ m / m.factorial : ℂ) •
      (insertion M u ^ m) (fun g n v => F.omega g n v) g n v) (key g n h) 0 0 v
    rw [(Supplements.forgetPush_eq_iff hM h).2 (isPushforward_insertion hM hΘ r h v)]
    refine sub_eq_zero.1 (eq_zero_of_integral_mul hM h fun γ => ?_)
    rw [sub_mul, map_sub, sub_eq_zero]
    simpa using (hlie h 0 0 v γ).symm.trans (h1 γ)

end UnitalCohFT

end
