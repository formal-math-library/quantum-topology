/-
Integrals along the fibre of products of crossed homomorphisms.
-/
import Canon.Lemmas.StableMappingClass.FibreIntegral.Basic
import Mathlib.RepresentationTheory.Basic

/-!
# The square of the pairing of two crossed homomorphisms

Let `E` be an extension of `G`, let `ι` and `κ` be crossed homomorphisms of `E` and of `G` with
values in a module `H` over `G`, and let `Q` be an invariant form on `H`.  On the homogeneous chains
of the fibre `κ` is the difference of a function, so the cocycle `Q (ι, κ)` of `E` is the coboundary
of a cochain that is not invariant.  Hence its square integrates along the fibre to the pairing of
`κ` with itself under the form that `ι ∪ ι` has on the fundamental class of the fibre.

## Main definitions and results

* `StableMappingClass.fibreForm`: the form on the module.
* `StableMappingClass.IsTransfer.exists_eval_crossed_mul`: the integral of the square.
-/

universe u

open Finsupp

noncomputable section

namespace StableMappingClass

variable {k G E : Type u} [CommRing k] [Group G] [Group E] {p : E →* G}

omit [Group E] in
/-- A function of the homogeneous simplices at a translated chain. -/
theorem linearCombination_translate {n : ℕ} (f : G × (Fin n → E) → k) (h : G)
    (c : FibreChain k G E n) :
    linearCombination k f (translate h c) =
      linearCombination k (fun b => f (h * b.1, b.2)) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single b r => simp [translate]

/-- A function of the homogeneous simplices at a boundary. -/
theorem linearCombination_fibreBoundary {n : ℕ} (f : G × (Fin n → E) → k)
    (c : FibreChain k G E (n + 1)) :
    linearCombination k f (fibreBoundary p n c) =
      linearCombination k (fun b => f (b.1 * p (b.2 0), fun i => b.2 i.succ) +
        ∑ j : Fin (n + 1), (-1 : k) ^ ((j : ℕ) + 1) * f (b.1, Fin.contractNth j (· * ·) b.2))
        c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single b r =>
    obtain ⟨γ, x⟩ := b
    simp only [fibreBoundary_single, map_add, map_sum, map_smul, linearCombination_single,
      smul_eq_mul, mul_add, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)

omit [Group G] [Group E] in
/-- A chain is additive in the function. -/
theorem linearCombination_fun_add {n : ℕ} (f f' : G × (Fin n → E) → k) (c : FibreChain k G E n) :
    linearCombination k (fun b => f b + f' b) c =
      linearCombination k f c + linearCombination k f' c := by
  simp [linearCombination_apply, Finsupp.sum, mul_add, Finset.sum_add_distrib]

section Crossed

variable {H : Type*} [AddCommGroup H] (ρ : Representation ℤ G H) (Q : H →ₗ[ℤ] H →ₗ[ℤ] k)
  (ι : E → H) (κ : G → H)

variable (p) in
/-- The form `(w, w') ↦ Q(ι, w) ∪ Q(ι, w')` on a chain of the fibre. -/
def fibreForm (c : FibreChain k G E 2) : H →ₗ[ℤ] H →ₗ[ℤ] k :=
  LinearMap.mk₂ ℤ (fun w w' => linearCombination k (fun b => Q (ρ b.1 (ι (b.2 0))) w *
      Q (ρ (b.1 * p (b.2 0)) (ι (b.2 1))) w') c)
    (fun w₁ w₂ w' => by simp only [map_add, add_mul, linearCombination_fun_add])
    (fun n w w' => by
      simp [linearCombination_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm, mul_assoc])
    (fun w w₁ w₂ => by simp only [map_add, mul_add, linearCombination_fun_add])
    (fun n w w' => by
      simp [linearCombination_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm])

/-- The value of the form. -/
theorem fibreForm_apply (c : FibreChain k G E 2) (w w' : H) :
    fibreForm p ρ Q ι c w w' = linearCombination k (fun b => Q (ρ b.1 (ι (b.2 0))) w *
      Q (ρ (b.1 * p (b.2 0)) (ι (b.2 1))) w') c :=
  rfl

variable {ρ Q ι κ} {T : ∀ n : ℕ, (Fin n → G) → FibreChain k G E (n + 2)}
  (hT : IsTransfer p T) (hQ : ∀ γ u v, Q (ρ γ u) (ρ γ v) = Q u v)
  (hι : ∀ x y, ι (x * y) = ι x + ρ (p x) (ι y)) (hκ : ∀ φ ψ, κ (φ * ψ) = κ φ + ρ φ (κ ψ))

include hT in
/-- The chain in degree zero is a cycle. -/
theorem IsTransfer.fibreBoundary_zero : fibreBoundary p 1 (T 0 ![]) = 0 :=
  hT.1 ![]

include hT in
/-- The boundary of the chain in degree one. -/
theorem IsTransfer.fibreBoundary_one (φ : G) :
    fibreBoundary p 2 (T 1 ![φ]) = translate φ (T 0 ![]) - T 0 ![] := by
  rw [hT.2 0, Fin.sum_univ_one, Subsingleton.elim (fun i : Fin 0 => (![φ] : Fin 1 → G) i.succ) ![],
    Subsingleton.elim (Fin.contractNth (0 : Fin 1) (· * ·) ![φ]) ![]]
  simp [sub_eq_add_neg]

include hT in
/-- The boundary of the chain in degree two. -/
theorem IsTransfer.fibreBoundary_two (φ ψ : G) :
    fibreBoundary p 3 (T 2 ![φ, ψ]) = translate φ (T 1 ![ψ]) - T 1 ![φ * ψ] + T 1 ![φ] := by
  rw [hT.2 1, Fin.sum_univ_two,
    show (fun i : Fin 1 => (![φ, ψ] : Fin 2 → G) i.succ) = ![ψ] from
      funext fun i => by fin_cases i; rfl,
    show Fin.contractNth (0 : Fin 2) (· * ·) ![φ, ψ] = ![φ * ψ] from
      funext fun i => by fin_cases i; rfl,
    show Fin.contractNth (1 : Fin 2) (· * ·) ![φ, ψ] = ![φ] from
      funext fun i => by fin_cases i; rfl]
  simp [sub_eq_add_neg, add_assoc]

include hι in
/-- The product of two of the linear cochains is closed. -/
theorem linearCombination_form_fibreBoundary (w w' : H) (c : FibreChain k G E 3) :
    linearCombination k (fun b : G × (Fin 2 → E) => Q (ρ b.1 (ι (b.2 0))) w *
      Q (ρ (b.1 * p (b.2 0)) (ι (b.2 1))) w') (fibreBoundary p 2 c) = 0 := by
  rw [linearCombination_fibreBoundary]
  refine (congrArg (fun f => linearCombination k f c) (funext fun b => ?_ :
    _ = (0 : G × (Fin 3 → E) → k))).trans (by simp)
  simp [Fin.sum_univ_succ, Fin.contractNth, hι, mul_assoc]
  ring

include hT hQ hι in
/-- The form on the fibre is invariant. -/
theorem IsTransfer.fibreForm_map (φ : G) (w w' : H) :
    fibreForm p ρ Q ι (T 0 ![]) (ρ φ w) (ρ φ w') = fibreForm p ρ Q ι (T 0 ![]) w w' := by
  have hadj : ∀ γ u v, Q (ρ γ u) (ρ φ v) = Q (ρ (φ⁻¹ * γ) u) v := fun γ u v => by
    rw [← hQ φ (ρ (φ⁻¹ * γ) u), ← Module.End.mul_apply (ρ φ) (ρ (φ⁻¹ * γ)), ← map_mul,
      mul_inv_cancel_left]
  have h := linearCombination_form_fibreBoundary (p := p) (Q := Q) hι w w' (T 1 ![φ⁻¹])
  rw [hT.fibreBoundary_one, map_sub, linearCombination_translate, sub_eq_zero] at h
  simp only [fibreForm_apply, hadj, ← mul_assoc]
  exact h

include hT hι in
/-- The form on the fibre is alternating up to sign. -/
theorem IsTransfer.fibreForm_swap (w w' : H) :
    fibreForm p ρ Q ι (T 0 ![]) w' w = -fibreForm p ρ Q ι (T 0 ![]) w w' := by
  have h := congrArg (linearCombination k fun b : G × (Fin 1 → E) =>
    Q (ρ b.1 (ι (b.2 0))) w * Q (ρ b.1 (ι (b.2 0))) w') hT.fibreBoundary_zero
  rw [linearCombination_fibreBoundary, map_zero] at h
  rw [← add_eq_zero_iff_eq_neg, fibreForm_apply, fibreForm_apply, ← linearCombination_fun_add]
  refine ((add_zero _).symm.trans (congrArg _ h.symm)).trans ?_
  rw [← linearCombination_fun_add]
  refine (congrArg (fun f => linearCombination k f (T 0 ![])) (funext fun b => ?_ :
    _ = (0 : G × (Fin 2 → E) → k))).trans (by simp)
  simp [Fin.sum_univ_succ, Fin.contractNth, hι]
  ring

omit [Group G] [Group E] in
/-- The evaluation of a cochain in terms of the homogeneous simplices. -/
theorem chainEval_eq_linearCombination {n : ℕ} (f : (Fin n → E) → k) (c : FibreChain k G E n) :
    chainEval f c = linearCombination k (fun b => f b.2) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single b r => simp [chainEval_single]

include hT hQ hι hκ in
/-- **The integral of the square of the pairing** of two crossed homomorphisms, one of the extension
and one of the base. -/
theorem IsTransfer.exists_eval_crossed_mul : ∃ s : G → k, ∀ φ ψ,
    chainEval (fun x : Fin 4 → E => Q (ι (x 0)) (ρ (p (x 0)) (κ (p (x 1)))) *
        Q (ι (x 2)) (ρ (p (x 2)) (κ (p (x 3))))) (T 2 ![φ, ψ]) =
      s φ + s ψ - s (φ * ψ) - fibreForm p ρ Q ι (T 0 ![]) (ρ φ⁻¹ (κ φ)) (κ ψ) := by
  -- the pairing is the coboundary of `A`, up to sign
  let m : E → E → k := fun x y => Q (ι x) (ρ (p x) (κ (p y)))
  let A : G → E → k := fun γ x => Q (ρ γ (ι x)) (κ (γ * p x))
  have h1 : κ 1 = 0 := by simpa using hκ 1 1
  let w : G → H := fun φ => ρ φ⁻¹ (κ φ)
  let a : G → k := fun φ => linearCombination k
    (fun b : G × (Fin 3 → E) => A b.1 (b.2 0) * m (b.2 1) (b.2 2)) (T 1 ![φ])
  let q : H → k := fun u => linearCombination k
    (fun b : G × (Fin 2 → E) => Q (ρ b.1 (ι (b.2 0))) u * A (b.1 * p (b.2 0)) (b.2 1)) (T 0 ![])
  have hadj : ∀ φ γ u v, Q (ρ (φ * γ) u) v = Q (ρ γ u) (ρ φ⁻¹ v) := fun φ γ u v => by
    rw [← hQ φ (ρ γ u), ← Module.End.mul_apply (ρ φ) (ρ γ), ← map_mul,
      ← Module.End.mul_apply (ρ φ) (ρ φ⁻¹), ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply]
  have hA : ∀ φ γ x, A (φ * γ) x = A γ x + Q (ρ γ (ι x)) (w φ) := fun φ γ x => by
    have h2 : ρ φ⁻¹ (κ (φ * (γ * p x))) = w φ + κ (γ * p x) := by
      rw [hκ, map_add, ← Module.End.mul_apply (ρ φ⁻¹) (ρ φ), ← map_mul, inv_mul_cancel, map_one,
        Module.End.one_apply]
    simp only [A]
    rw [mul_assoc, hadj, h2, map_add, add_comm]
  have hw : ∀ φ ψ, ρ ψ⁻¹ (w φ) = w (φ * ψ) - w ψ := fun φ ψ => by
    simp only [w, hκ, map_add, _root_.mul_inv_rev, map_mul, Module.End.mul_apply]
    rw [← Module.End.mul_apply (ρ φ⁻¹) (ρ φ), ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply, add_sub_cancel_right]
  have hq : ∀ u v, q (u - v) = q u - q v := fun u v => by
    rw [eq_sub_iff_add_eq, ← linearCombination_fun_add]
    simp only [q, ← add_mul, ← map_add, sub_add_cancel]
  refine ⟨fun φ => q (w φ) - a φ, fun φ ψ => ?_⟩
  -- the square is a coboundary of cochains that are not invariant
  have e₁ : chainEval (fun x : Fin 4 → E => m (x 0) (x 1) * m (x 2) (x 3)) (T 2 ![φ, ψ]) =
      -linearCombination k (fun b : G × (Fin 3 → E) => A b.1 (b.2 0) * m (b.2 1) (b.2 2))
        (fibreBoundary p 3 (T 2 ![φ, ψ])) := by
    rw [chainEval_eq_linearCombination, eq_neg_iff_add_eq_zero, linearCombination_fibreBoundary,
      ← linearCombination_fun_add]
    refine (congrArg (fun f => linearCombination k f _) (funext fun b => ?_ :
      _ = (0 : G × (Fin 4 → E) → k))).trans (by simp)
    simp [Fin.sum_univ_succ, Fin.contractNth, hι, hκ, hQ, A, m]
    ring
  have e₂ : linearCombination k (fun b : G × (Fin 3 → E) => A b.1 (b.2 0) * m (b.2 1) (b.2 2))
      (translate φ (T 1 ![ψ])) = a ψ + linearCombination k
        (fun b : G × (Fin 3 → E) => Q (ρ b.1 (ι (b.2 0))) (w φ) * m (b.2 1) (b.2 2))
          (T 1 ![ψ]) := by
    rw [linearCombination_translate, ← linearCombination_fun_add]
    simp only [hA, add_mul]
  have e₃ : linearCombination k
      (fun b : G × (Fin 3 → E) => Q (ρ b.1 (ι (b.2 0))) (w φ) * m (b.2 1) (b.2 2)) (T 1 ![ψ]) =
      linearCombination k (fun b : G × (Fin 2 → E) => Q (ρ b.1 (ι (b.2 0))) (w φ) *
        A (b.1 * p (b.2 0)) (b.2 1)) (fibreBoundary p 2 (T 1 ![ψ])) := by
    rw [linearCombination_fibreBoundary]
    refine congrArg (fun f => linearCombination k f _) (funext fun b => ?_)
    simp [Fin.sum_univ_succ, Fin.contractNth, hι, hκ, hQ, A, m]
    ring
  have e₄ : linearCombination k (fun b : G × (Fin 2 → E) => Q (ρ b.1 (ι (b.2 0))) (w φ) *
      A (b.1 * p (b.2 0)) (b.2 1)) (translate ψ (T 0 ![])) =
      q (ρ ψ⁻¹ (w φ)) + fibreForm p ρ Q ι (T 0 ![]) (ρ ψ⁻¹ (w φ)) (ρ ψ⁻¹ (κ ψ)) := by
    rw [linearCombination_translate, fibreForm_apply, ← linearCombination_fun_add]
    simp only [hadj, mul_assoc, hA, mul_add]
    rfl
  rw [hT.fibreBoundary_two, map_add, map_sub, e₂, e₃, hT.fibreBoundary_one, map_sub, e₄,
    hT.fibreForm_map hQ hι, hw, hq] at e₁
  refine e₁.trans ?_
  simp only [a, q, w]
  ring

end Crossed

end StableMappingClass
